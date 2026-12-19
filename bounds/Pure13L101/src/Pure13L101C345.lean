import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58365 : Forces 13 101 10 [1,5,0,8,0,2,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58366 : Forces 13 101 10 [1,5,9,8,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6574d120e61a3148),(1,p 0x6534d120e61a3148)] ?_
  decide +kernel

theorem step110676 : Forces 13 101 11 [1,5,0,8,9,2,0,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step110677 : Forces 13 101 11 [1,5,10,8,9,2,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step110678 : Forces 13 101 11 [1,5,0,8,9,2,10,0,0,0,4,3] [] Required := by
  refine priced 10004 [(667,p 0x196572507128308414420834618830c2),(2000,p 0x174c842018c6),(666,p 0xaa64210),(667,p 0x264210),(667,p 0x4a52)] ?_
  decide +kernel

theorem step265592 : Forces 13 101 13 [1,5,0,8,9,2,0,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265593 : Forces 13 101 13 [1,5,12,8,9,2,0,10,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step265594 : Forces 13 101 13 [1,5,0,8,9,2,12,10,0,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x32c98940949c4a4c34618830c2),(1667,p 0x2a4a52)] ?_
  decide +kernel

theorem step355340 : Forces 13 101 14 [1,5,0,8,9,2,0,10,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355341 : Forces 13 101 14 [1,5,13,8,9,2,0,10,12,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step355342 : Forces 13 101 14 [1,5,0,8,9,2,13,10,12,0,4,3] [] Required := by
  refine priced 9996 [(833,p 0x64c524629034618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step355343 : Forces 13 101 14 [1,5,0,8,9,2,0,10,12,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265595 : Forces 13 101 13 [1,5,0,8,9,2,0,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step355340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355342⟩, True.intro⟩, True.intro⟩, step355343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265596 : Forces 13 101 13 [1,5,0,8,9,2,0,10,0,12,4,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177710 : Forces 13 101 12 [1,5,0,8,9,2,0,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step265592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265594⟩, True.intro⟩, step265595⟩, step265596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110679 : Forces 13 101 11 [1,5,0,8,9,2,0,10,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177710
  decide +kernel

theorem step265597 : Forces 13 101 13 [1,5,0,8,9,2,0,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265598 : Forces 13 101 13 [1,5,12,8,9,2,0,0,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step355344 : Forces 13 101 14 [1,5,0,8,9,2,12,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355345 : Forces 13 101 14 [1,5,13,8,9,2,12,0,10,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step355346 : Forces 13 101 14 [1,5,0,8,9,2,12,13,10,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355347 : Forces 13 101 14 [1,5,0,8,9,2,12,0,10,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265599 : Forces 13 101 13 [1,5,0,8,9,2,12,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step355344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355346⟩, True.intro⟩, step355347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355348 : Forces 13 101 14 [1,5,0,8,9,2,0,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355349 : Forces 13 101 14 [1,5,13,8,9,2,0,12,10,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step407053 : Forces 13 101 15 [1,5,0,8,9,2,13,12,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407054 : Forces 13 101 15 [1,5,14,8,9,2,13,12,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407055 : Forces 13 101 15 [1,5,0,8,9,2,13,12,10,14,4,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step355350 : Forces 13 101 14 [1,5,0,8,9,2,13,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step407053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355351 : Forces 13 101 14 [1,5,0,8,9,2,0,12,10,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265600 : Forces 13 101 13 [1,5,0,8,9,2,0,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step355348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355350⟩, True.intro⟩, True.intro⟩, step355351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265601 : Forces 13 101 13 [1,5,0,8,9,2,0,0,10,12,4,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177711 : Forces 13 101 12 [1,5,0,8,9,2,0,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step265597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265599⟩, step265600⟩, True.intro⟩, step265601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110680 : Forces 13 101 11 [1,5,0,8,9,2,0,0,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177711
  decide +kernel

theorem step110681 : Forces 13 101 11 [1,5,0,8,9,2,0,0,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step58367 : Forces 13 101 10 [1,5,0,8,9,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step110676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110678⟩, step110679⟩, step110680⟩, step110681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110682 : Forces 13 101 11 [1,5,0,8,0,2,9,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step110683 : Forces 13 101 11 [1,5,10,8,0,2,9,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step110684 : Forces 13 101 11 [1,5,0,8,10,2,9,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x6574c841c420c24418820c2),(1666,p 0xaa64210),(1667,p 0x264210)] ?_
  decide +kernel

theorem step265602 : Forces 13 101 13 [1,5,0,8,0,2,9,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step355352 : Forces 13 101 14 [1,5,12,8,0,2,9,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step355353 : Forces 13 101 14 [1,5,12,8,13,2,9,10,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407056 : Forces 13 101 15 [1,5,12,8,0,2,9,10,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407057 : Forces 13 101 15 [1,5,12,8,14,2,9,10,13,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step407058 : Forces 13 101 15 [1,5,12,8,0,2,9,10,13,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355354 : Forces 13 101 14 [1,5,12,8,0,2,9,10,13,0,4,3] [] Required := by
  refine splitGap ?_ step407056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355355 : Forces 13 101 14 [1,5,12,8,0,2,9,10,0,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step265603 : Forces 13 101 13 [1,5,12,8,0,2,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step355352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355354⟩, step355355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355356 : Forces 13 101 14 [1,5,0,8,12,2,9,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355357 : Forces 13 101 14 [1,5,13,8,12,2,9,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step355358 : Forces 13 101 14 [1,5,0,8,12,2,9,10,13,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355359 : Forces 13 101 14 [1,5,0,8,12,2,9,10,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step265604 : Forces 13 101 13 [1,5,0,8,12,2,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step355356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355358⟩, step355359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355360 : Forces 13 101 14 [1,5,0,8,0,2,9,10,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355361 : Forces 13 101 14 [1,5,13,8,0,2,9,10,12,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step355362 : Forces 13 101 14 [1,5,0,8,13,2,9,10,12,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407059 : Forces 13 101 15 [1,5,0,8,0,2,9,10,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407060 : Forces 13 101 15 [1,5,14,8,0,2,9,10,12,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step407061 : Forces 13 101 15 [1,5,0,8,14,2,9,10,12,13,4,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step355363 : Forces 13 101 14 [1,5,0,8,0,2,9,10,12,13,4,3] [] Required := by
  refine splitGap ?_ step407059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407060⟩, True.intro⟩, step407061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265605 : Forces 13 101 13 [1,5,0,8,0,2,9,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step355360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355361⟩, True.intro⟩, step355362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265606 : Forces 13 101 13 [1,5,0,8,0,2,9,10,0,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177712 : Forces 13 101 12 [1,5,0,8,0,2,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step265602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265603⟩, True.intro⟩, step265604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265605⟩, step265606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110685 : Forces 13 101 11 [1,5,0,8,0,2,9,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177712
  decide +kernel

theorem step265607 : Forces 13 101 13 [1,5,0,8,0,2,9,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355364 : Forces 13 101 14 [1,5,12,8,0,2,9,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355365 : Forces 13 101 14 [1,5,12,8,13,2,9,0,10,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step407062 : Forces 13 101 15 [1,5,12,8,0,2,9,13,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407063 : Forces 13 101 15 [1,5,12,8,14,2,9,13,10,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step407064 : Forces 13 101 15 [1,5,12,8,0,2,9,13,10,14,4,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355366 : Forces 13 101 14 [1,5,12,8,0,2,9,13,10,0,4,3] [] Required := by
  refine splitGap ?_ step407062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355367 : Forces 13 101 14 [1,5,12,8,0,2,9,0,10,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step265608 : Forces 13 101 13 [1,5,12,8,0,2,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step355364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355365⟩, True.intro⟩, True.intro⟩, step355366⟩, True.intro⟩, step355367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355368 : Forces 13 101 14 [1,5,0,8,12,2,9,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355369 : Forces 13 101 14 [1,5,13,8,12,2,9,0,10,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step355370 : Forces 13 101 14 [1,5,0,8,12,2,9,13,10,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355371 : Forces 13 101 14 [1,5,0,8,12,2,9,0,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step265609 : Forces 13 101 13 [1,5,0,8,12,2,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step355368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355370⟩, True.intro⟩, step355371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355372 : Forces 13 101 14 [1,5,0,8,0,2,9,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355373 : Forces 13 101 14 [1,5,13,8,0,2,9,12,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step355374 : Forces 13 101 14 [1,5,0,8,13,2,9,12,10,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355375 : Forces 13 101 14 [1,5,0,8,0,2,9,12,10,13,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265610 : Forces 13 101 13 [1,5,0,8,0,2,9,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step355372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355373⟩, True.intro⟩, step355374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355376 : Forces 13 101 14 [1,5,0,8,0,2,9,0,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355377 : Forces 13 101 14 [1,5,13,8,0,2,9,0,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407065 : Forces 13 101 15 [1,5,0,8,13,2,9,0,10,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407066 : Forces 13 101 15 [1,5,14,8,13,2,9,0,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407067 : Forces 13 101 15 [1,5,0,8,13,2,9,14,10,12,4,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step355378 : Forces 13 101 14 [1,5,0,8,13,2,9,0,10,12,4,3] [] Required := by
  refine splitGap ?_ step407065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355379 : Forces 13 101 14 [1,5,0,8,0,2,9,13,10,12,4,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step265611 : Forces 13 101 13 [1,5,0,8,0,2,9,0,10,12,4,3] [] Required := by
  refine splitGap ?_ step355376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355377⟩, True.intro⟩, step355378⟩, True.intro⟩, True.intro⟩, step355379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177713 : Forces 13 101 12 [1,5,0,8,0,2,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step265607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265608⟩, True.intro⟩, step265609⟩, True.intro⟩, True.intro⟩, step265610⟩, True.intro⟩, step265611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110686 : Forces 13 101 11 [1,5,0,8,0,2,9,0,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177713
  decide +kernel

theorem step265612 : Forces 13 101 13 [1,5,0,8,0,2,9,0,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265613 : Forces 13 101 13 [1,5,12,8,0,2,9,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265614 : Forces 13 101 13 [1,5,0,8,12,2,9,0,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step355380 : Forces 13 101 14 [1,5,0,8,0,2,9,12,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355381 : Forces 13 101 14 [1,5,13,8,0,2,9,12,0,10,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step355382 : Forces 13 101 14 [1,5,0,8,13,2,9,12,0,10,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355383 : Forces 13 101 14 [1,5,0,8,0,2,9,12,13,10,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265615 : Forces 13 101 13 [1,5,0,8,0,2,9,12,0,10,4,3] [] Required := by
  refine splitGap ?_ step355380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355381⟩, True.intro⟩, step355382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355384 : Forces 13 101 14 [1,5,0,8,0,2,9,0,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355385 : Forces 13 101 14 [1,5,13,8,0,2,9,0,12,10,4,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step355386 : Forces 13 101 14 [1,5,0,8,13,2,9,0,12,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step355387 : Forces 13 101 14 [1,5,0,8,0,2,9,13,12,10,4,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step265616 : Forces 13 101 13 [1,5,0,8,0,2,9,0,12,10,4,3] [] Required := by
  refine splitGap ?_ step355384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355385⟩, True.intro⟩, step355386⟩, True.intro⟩, True.intro⟩, step355387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177714 : Forces 13 101 12 [1,5,0,8,0,2,9,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step265612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265613⟩, True.intro⟩, step265614⟩, True.intro⟩, True.intro⟩, step265615⟩, step265616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110687 : Forces 13 101 11 [1,5,0,8,0,2,9,0,0,10,4,3] [] Required := by
  refine advance 5 7 ?_ step177714
  decide +kernel

theorem step58368 : Forces 13 101 10 [1,5,0,8,0,2,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step110682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110683⟩, True.intro⟩, step110684⟩, True.intro⟩, True.intro⟩, step110685⟩, step110686⟩, step110687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110688 : Forces 13 101 11 [1,5,0,8,0,2,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110689 : Forces 13 101 11 [1,5,10,8,0,2,0,9,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step177715 : Forces 13 101 12 [1,5,0,8,10,2,0,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step177716 : Forces 13 101 12 [1,5,11,8,10,2,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177717 : Forces 13 101 12 [1,5,0,8,10,2,11,9,0,0,4,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step177718 : Forces 13 101 12 [1,5,0,8,10,2,0,9,11,0,4,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step177719 : Forces 13 101 12 [1,5,0,8,10,2,0,9,0,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step110690 : Forces 13 101 11 [1,5,0,8,10,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step177715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177717⟩, True.intro⟩, step177718⟩, step177719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177720 : Forces 13 101 12 [1,5,0,8,0,2,10,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177721 : Forces 13 101 12 [1,5,11,8,0,2,10,9,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step177722 : Forces 13 101 12 [1,5,0,8,11,2,10,9,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step355388 : Forces 13 101 14 [1,5,0,8,0,2,10,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355389 : Forces 13 101 14 [1,5,13,8,0,2,10,9,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step355390 : Forces 13 101 14 [1,5,0,8,13,2,10,9,11,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step355391 : Forces 13 101 14 [1,5,0,8,0,2,10,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265617 : Forces 13 101 13 [1,5,0,8,0,2,10,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step355388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355389⟩, True.intro⟩, step355390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177723 : Forces 13 101 12 [1,5,0,8,0,2,10,9,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265617
  decide +kernel

theorem step355392 : Forces 13 101 14 [1,5,0,8,0,2,10,9,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355393 : Forces 13 101 14 [1,5,13,8,0,2,10,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355394 : Forces 13 101 14 [1,5,0,8,13,2,10,9,0,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step407068 : Forces 13 101 15 [1,5,0,8,0,2,10,9,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407069 : Forces 13 101 15 [1,5,14,8,0,2,10,9,13,11,4,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step407070 : Forces 13 101 15 [1,5,0,8,14,2,10,9,13,11,4,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step355395 : Forces 13 101 14 [1,5,0,8,0,2,10,9,13,11,4,3] [] Required := by
  refine splitGap ?_ step407068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407069⟩, True.intro⟩, step407070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265618 : Forces 13 101 13 [1,5,0,8,0,2,10,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step355392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355393⟩, True.intro⟩, step355394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177724 : Forces 13 101 12 [1,5,0,8,0,2,10,9,0,11,4,3] [] Required := by
  refine advance 5 7 ?_ step265618
  decide +kernel

theorem step110691 : Forces 13 101 11 [1,5,0,8,0,2,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step177720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177721⟩, True.intro⟩, step177722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177723⟩, step177724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177725 : Forces 13 101 12 [1,5,0,8,0,2,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177726 : Forces 13 101 12 [1,5,11,8,0,2,0,9,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177727 : Forces 13 101 12 [1,5,0,8,11,2,0,9,10,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step265619 : Forces 13 101 13 [1,5,0,8,0,2,11,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265620 : Forces 13 101 13 [1,5,12,8,0,2,11,9,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step265621 : Forces 13 101 13 [1,5,0,8,12,2,11,9,10,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step265622 : Forces 13 101 13 [1,5,0,8,0,2,11,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step177728 : Forces 13 101 12 [1,5,0,8,0,2,11,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step265619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265620⟩, True.intro⟩, step265621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265623 : Forces 13 101 13 [1,5,0,8,0,2,0,9,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265624 : Forces 13 101 13 [1,5,12,8,0,2,0,9,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step355396 : Forces 13 101 14 [1,5,0,8,12,2,0,9,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step355397 : Forces 13 101 14 [1,5,13,8,12,2,0,9,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355398 : Forces 13 101 14 [1,5,0,8,12,2,13,9,10,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265625 : Forces 13 101 13 [1,5,0,8,12,2,0,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step355396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265626 : Forces 13 101 13 [1,5,0,8,0,2,12,9,10,11,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177729 : Forces 13 101 12 [1,5,0,8,0,2,0,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step265623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265624⟩, True.intro⟩, step265625⟩, True.intro⟩, step265626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110692 : Forces 13 101 11 [1,5,0,8,0,2,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step177725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177726⟩, True.intro⟩, step177727⟩, True.intro⟩, step177728⟩, True.intro⟩, True.intro⟩, step177729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177730 : Forces 13 101 12 [1,5,0,8,0,2,0,9,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177731 : Forces 13 101 12 [1,5,11,8,0,2,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265627 : Forces 13 101 13 [1,5,0,8,11,2,0,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265628 : Forces 13 101 13 [1,5,12,8,11,2,0,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265629 : Forces 13 101 13 [1,5,0,8,11,2,12,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step265630 : Forces 13 101 13 [1,5,0,8,11,2,0,9,12,10,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step177732 : Forces 13 101 12 [1,5,0,8,11,2,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step265627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265629⟩, True.intro⟩, step265630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265631 : Forces 13 101 13 [1,5,0,8,0,2,11,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265632 : Forces 13 101 13 [1,5,12,8,0,2,11,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265633 : Forces 13 101 13 [1,5,0,8,12,2,11,9,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265634 : Forces 13 101 13 [1,5,0,8,0,2,11,9,12,10,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step177733 : Forces 13 101 12 [1,5,0,8,0,2,11,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step265631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265632⟩, True.intro⟩, step265633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265635 : Forces 13 101 13 [1,5,0,8,0,2,0,9,11,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265636 : Forces 13 101 13 [1,5,12,8,0,2,0,9,11,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265637 : Forces 13 101 13 [1,5,0,8,12,2,0,9,11,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265638 : Forces 13 101 13 [1,5,0,8,0,2,12,9,11,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177734 : Forces 13 101 12 [1,5,0,8,0,2,0,9,11,10,4,3] [] Required := by
  refine splitGap ?_ step265635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265636⟩, True.intro⟩, step265637⟩, True.intro⟩, step265638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110693 : Forces 13 101 11 [1,5,0,8,0,2,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step177730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177731⟩, True.intro⟩, step177732⟩, True.intro⟩, step177733⟩, True.intro⟩, step177734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58369 : Forces 13 101 10 [1,5,0,8,0,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step110688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110689⟩, True.intro⟩, step110690⟩, True.intro⟩, step110691⟩, True.intro⟩, step110692⟩, step110693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110694 : Forces 13 101 11 [1,5,0,8,0,2,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177735 : Forces 13 101 12 [1,5,10,8,0,2,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177736 : Forces 13 101 12 [1,5,10,8,11,2,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step265639 : Forces 13 101 13 [1,5,10,8,0,2,11,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step265640 : Forces 13 101 13 [1,5,10,8,12,2,11,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step265641 : Forces 13 101 13 [1,5,10,8,0,2,11,12,9,0,4,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step265642 : Forces 13 101 13 [1,5,10,8,0,2,11,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177737 : Forces 13 101 12 [1,5,10,8,0,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265640⟩, True.intro⟩, True.intro⟩, step265641⟩, True.intro⟩, step265642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265643 : Forces 13 101 13 [1,5,10,8,0,2,0,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265644 : Forces 13 101 13 [1,5,10,8,12,2,0,11,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step265645 : Forces 13 101 13 [1,5,10,8,0,2,12,11,9,0,4,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step265646 : Forces 13 101 13 [1,5,10,8,0,2,0,11,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177738 : Forces 13 101 12 [1,5,10,8,0,2,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step265643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265644⟩, True.intro⟩, step265645⟩, True.intro⟩, True.intro⟩, step265646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177739 : Forces 13 101 12 [1,5,10,8,0,2,0,0,9,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step110695 : Forces 13 101 11 [1,5,10,8,0,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177736⟩, True.intro⟩, step177737⟩, step177738⟩, True.intro⟩, step177739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177740 : Forces 13 101 12 [1,5,0,8,10,2,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step177741 : Forces 13 101 12 [1,5,11,8,10,2,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step407071 : Forces 13 101 15 [1,5,0,8,10,2,11,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407072 : Forces 13 101 15 [1,5,14,8,10,2,11,0,9,0,4,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step407073 : Forces 13 101 15 [1,5,0,8,10,2,11,14,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step407074 : Forces 13 101 15 [1,5,0,8,10,2,11,0,9,14,4,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step355399 : Forces 13 101 14 [1,5,0,8,10,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407073⟩, True.intro⟩, step407074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265647 : Forces 13 101 13 [1,5,0,8,10,2,11,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355399
  decide +kernel

theorem step177742 : Forces 13 101 12 [1,5,0,8,10,2,11,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265647
  decide +kernel

theorem step177743 : Forces 13 101 12 [1,5,0,8,10,2,0,11,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step177744 : Forces 13 101 12 [1,5,0,8,10,2,0,0,9,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step110696 : Forces 13 101 11 [1,5,0,8,10,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177742⟩, step177743⟩, True.intro⟩, step177744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177745 : Forces 13 101 12 [1,5,0,8,0,2,10,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355400 : Forces 13 101 14 [1,5,11,8,0,2,10,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355401 : Forces 13 101 14 [1,5,11,8,13,2,10,0,9,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step355402 : Forces 13 101 14 [1,5,11,8,0,2,10,13,9,0,4,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step355403 : Forces 13 101 14 [1,5,11,8,0,2,10,0,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265648 : Forces 13 101 13 [1,5,11,8,0,2,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step355400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355401⟩, True.intro⟩, True.intro⟩, step355402⟩, True.intro⟩, step355403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177746 : Forces 13 101 12 [1,5,11,8,0,2,10,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265648
  decide +kernel

theorem step407075 : Forces 13 101 15 [1,5,0,8,11,2,10,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407076 : Forces 13 101 15 [1,5,14,8,11,2,10,0,9,0,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407077 : Forces 13 101 15 [1,5,0,8,11,2,10,14,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step407078 : Forces 13 101 15 [1,5,0,8,11,2,10,0,9,14,4,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step355404 : Forces 13 101 14 [1,5,0,8,11,2,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407077⟩, True.intro⟩, step407078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265649 : Forces 13 101 13 [1,5,0,8,11,2,10,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355404
  decide +kernel

theorem step177747 : Forces 13 101 12 [1,5,0,8,11,2,10,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265649
  decide +kernel

theorem step355405 : Forces 13 101 14 [1,5,0,8,0,2,10,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355406 : Forces 13 101 14 [1,5,13,8,0,2,10,11,9,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step355407 : Forces 13 101 14 [1,5,0,8,13,2,10,11,9,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355408 : Forces 13 101 14 [1,5,0,8,0,2,10,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265650 : Forces 13 101 13 [1,5,0,8,0,2,10,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355406⟩, True.intro⟩, step355407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177748 : Forces 13 101 12 [1,5,0,8,0,2,10,11,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265650
  decide +kernel

theorem step355409 : Forces 13 101 14 [1,5,0,8,0,2,10,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355410 : Forces 13 101 14 [1,5,13,8,0,2,10,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355411 : Forces 13 101 14 [1,5,0,8,13,2,10,0,9,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step407079 : Forces 13 101 15 [1,5,0,8,0,2,10,13,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407080 : Forces 13 101 15 [1,5,14,8,0,2,10,13,9,11,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step407081 : Forces 13 101 15 [1,5,0,8,14,2,10,13,9,11,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step355412 : Forces 13 101 14 [1,5,0,8,0,2,10,13,9,11,4,3] [] Required := by
  refine splitGap ?_ step407079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407080⟩, True.intro⟩, step407081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265651 : Forces 13 101 13 [1,5,0,8,0,2,10,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step355409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355410⟩, True.intro⟩, step355411⟩, True.intro⟩, True.intro⟩, step355412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177749 : Forces 13 101 12 [1,5,0,8,0,2,10,0,9,11,4,3] [] Required := by
  refine advance 5 7 ?_ step265651
  decide +kernel

theorem step110697 : Forces 13 101 11 [1,5,0,8,0,2,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177746⟩, True.intro⟩, step177747⟩, True.intro⟩, True.intro⟩, step177748⟩, True.intro⟩, step177749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177750 : Forces 13 101 12 [1,5,0,8,0,2,0,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177751 : Forces 13 101 12 [1,5,11,8,0,2,0,10,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177752 : Forces 13 101 12 [1,5,0,8,11,2,0,10,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step265652 : Forces 13 101 13 [1,5,0,8,0,2,11,10,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407082 : Forces 13 101 15 [1,5,12,8,0,2,11,10,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407083 : Forces 13 101 15 [1,5,12,8,14,2,11,10,9,0,4,3] [] Required := by
  refine priced 9996 [(345,p 0x19314918a40a51c528c),(689,p 0x64c5246290)] ?_
  decide +kernel

theorem step407084 : Forces 13 101 15 [1,5,12,8,0,2,11,10,9,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step355413 : Forces 13 101 14 [1,5,12,8,0,2,11,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step407082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265653 : Forces 13 101 13 [1,5,12,8,0,2,11,10,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355413
  decide +kernel

theorem step433452 : Forces 13 101 16 [1,5,0,8,12,2,11,10,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433453 : Forces 13 101 16 [1,5,15,8,12,2,11,10,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step433454 : Forces 13 101 16 [1,5,0,8,12,2,11,10,9,15,4,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step407085 : Forces 13 101 15 [1,5,0,8,12,2,11,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step433452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355414 : Forces 13 101 14 [1,5,0,8,12,2,11,10,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407085
  decide +kernel

theorem step265654 : Forces 13 101 13 [1,5,0,8,12,2,11,10,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355414
  decide +kernel

theorem step265655 : Forces 13 101 13 [1,5,0,8,0,2,11,10,9,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step177753 : Forces 13 101 12 [1,5,0,8,0,2,11,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step265652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265653⟩, True.intro⟩, step265654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265656 : Forces 13 101 13 [1,5,0,8,0,2,0,10,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265657 : Forces 13 101 13 [1,5,12,8,0,2,0,10,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265658 : Forces 13 101 13 [1,5,0,8,12,2,0,10,9,11,4,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step265659 : Forces 13 101 13 [1,5,0,8,0,2,12,10,9,11,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step177754 : Forces 13 101 12 [1,5,0,8,0,2,0,10,9,11,4,3] [] Required := by
  refine splitGap ?_ step265656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265657⟩, True.intro⟩, step265658⟩, True.intro⟩, step265659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110698 : Forces 13 101 11 [1,5,0,8,0,2,0,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step177750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177751⟩, True.intro⟩, step177752⟩, True.intro⟩, step177753⟩, True.intro⟩, True.intro⟩, step177754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177755 : Forces 13 101 12 [1,5,0,8,0,2,0,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177756 : Forces 13 101 12 [1,5,11,8,0,2,0,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step177757 : Forces 13 101 12 [1,5,0,8,11,2,0,0,9,10,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step265660 : Forces 13 101 13 [1,5,0,8,0,2,11,0,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step265661 : Forces 13 101 13 [1,5,12,8,0,2,11,0,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265662 : Forces 13 101 13 [1,5,0,8,12,2,11,0,9,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265663 : Forces 13 101 13 [1,5,0,8,0,2,11,12,9,10,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step177758 : Forces 13 101 12 [1,5,0,8,0,2,11,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step265660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265661⟩, True.intro⟩, step265662⟩, True.intro⟩, True.intro⟩, step265663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265664 : Forces 13 101 13 [1,5,0,8,0,2,0,11,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265665 : Forces 13 101 13 [1,5,12,8,0,2,0,11,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265666 : Forces 13 101 13 [1,5,0,8,12,2,0,11,9,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265667 : Forces 13 101 13 [1,5,0,8,0,2,12,11,9,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177759 : Forces 13 101 12 [1,5,0,8,0,2,0,11,9,10,4,3] [] Required := by
  refine splitGap ?_ step265664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265665⟩, True.intro⟩, step265666⟩, True.intro⟩, step265667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110699 : Forces 13 101 11 [1,5,0,8,0,2,0,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step177755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177756⟩, True.intro⟩, step177757⟩, True.intro⟩, step177758⟩, step177759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58370 : Forces 13 101 10 [1,5,0,8,0,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step110694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110695⟩, True.intro⟩, step110696⟩, True.intro⟩, step110697⟩, step110698⟩, True.intro⟩, step110699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110700 : Forces 13 101 11 [1,5,0,8,0,2,0,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110701 : Forces 13 101 11 [1,5,10,8,0,2,0,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177760 : Forces 13 101 12 [1,5,0,8,10,2,0,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step177761 : Forces 13 101 12 [1,5,11,8,10,2,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177762 : Forces 13 101 12 [1,5,0,8,10,2,11,0,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step407086 : Forces 13 101 15 [1,5,0,8,10,2,0,11,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step407087 : Forces 13 101 15 [1,5,14,8,10,2,0,11,0,9,4,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step407088 : Forces 13 101 15 [1,5,0,8,10,2,14,11,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step433455 : Forces 13 101 16 [1,5,0,8,10,2,0,11,14,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433456 : Forces 13 101 16 [1,5,15,8,10,2,0,11,14,9,4,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step433457 : Forces 13 101 16 [1,5,0,8,10,2,15,11,14,9,4,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step407089 : Forces 13 101 15 [1,5,0,8,10,2,0,11,14,9,4,3] [] Required := by
  refine splitGap ?_ step433455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355415 : Forces 13 101 14 [1,5,0,8,10,2,0,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step407086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407088⟩, True.intro⟩, step407089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265668 : Forces 13 101 13 [1,5,0,8,10,2,0,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355415
  decide +kernel

theorem step177763 : Forces 13 101 12 [1,5,0,8,10,2,0,11,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step265668
  decide +kernel

theorem step177764 : Forces 13 101 12 [1,5,0,8,10,2,0,0,11,9,4,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step110702 : Forces 13 101 11 [1,5,0,8,10,2,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step177760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177762⟩, step177763⟩, step177764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177765 : Forces 13 101 12 [1,5,0,8,0,2,10,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177766 : Forces 13 101 12 [1,5,11,8,0,2,10,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177767 : Forces 13 101 12 [1,5,0,8,11,2,10,0,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step407090 : Forces 13 101 15 [1,5,0,8,0,2,10,11,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407091 : Forces 13 101 15 [1,5,14,8,0,2,10,11,0,9,4,3] [] Required := by
  refine priced 5 [(1,p 0x1925281e3148)] ?_
  decide +kernel

theorem step407092 : Forces 13 101 15 [1,5,0,8,14,2,10,11,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step407093 : Forces 13 101 15 [1,5,0,8,0,2,10,11,14,9,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step355416 : Forces 13 101 14 [1,5,0,8,0,2,10,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step407090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407091⟩, True.intro⟩, step407092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265669 : Forces 13 101 13 [1,5,0,8,0,2,10,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355416
  decide +kernel

theorem step177768 : Forces 13 101 12 [1,5,0,8,0,2,10,11,0,9,4,3] [] Required := by
  refine advance 5 7 ?_ step265669
  decide +kernel

theorem step407094 : Forces 13 101 15 [1,5,0,8,0,2,10,0,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step407095 : Forces 13 101 15 [1,5,14,8,0,2,10,0,11,9,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step407096 : Forces 13 101 15 [1,5,0,8,14,2,10,0,11,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step407097 : Forces 13 101 15 [1,5,0,8,0,2,10,14,11,9,4,3] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step355417 : Forces 13 101 14 [1,5,0,8,0,2,10,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step407094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407095⟩, True.intro⟩, step407096⟩, True.intro⟩, True.intro⟩, step407097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265670 : Forces 13 101 13 [1,5,0,8,0,2,10,0,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355417
  decide +kernel

theorem step177769 : Forces 13 101 12 [1,5,0,8,0,2,10,0,11,9,4,3] [] Required := by
  refine advance 5 7 ?_ step265670
  decide +kernel

theorem step110703 : Forces 13 101 11 [1,5,0,8,0,2,10,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step177765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177766⟩, True.intro⟩, step177767⟩, True.intro⟩, True.intro⟩, step177768⟩, step177769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177770 : Forces 13 101 12 [1,5,0,8,0,2,0,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177771 : Forces 13 101 12 [1,5,11,8,0,2,0,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177772 : Forces 13 101 12 [1,5,0,8,11,2,0,10,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177773 : Forces 13 101 12 [1,5,0,8,0,2,11,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step265671 : Forces 13 101 13 [1,5,0,8,0,2,0,10,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265672 : Forces 13 101 13 [1,5,12,8,0,2,0,10,11,9,4,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step265673 : Forces 13 101 13 [1,5,0,8,12,2,0,10,11,9,4,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step265674 : Forces 13 101 13 [1,5,0,8,0,2,12,10,11,9,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step177774 : Forces 13 101 12 [1,5,0,8,0,2,0,10,11,9,4,3] [] Required := by
  refine splitGap ?_ step265671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265672⟩, True.intro⟩, step265673⟩, True.intro⟩, step265674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110704 : Forces 13 101 11 [1,5,0,8,0,2,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step177770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177771⟩, True.intro⟩, step177772⟩, True.intro⟩, step177773⟩, True.intro⟩, step177774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177775 : Forces 13 101 12 [1,5,0,8,0,2,0,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177776 : Forces 13 101 12 [1,5,11,8,0,2,0,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177777 : Forces 13 101 12 [1,5,0,8,11,2,0,0,10,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177778 : Forces 13 101 12 [1,5,0,8,0,2,11,0,10,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step265675 : Forces 13 101 13 [1,5,0,8,0,2,0,11,10,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265676 : Forces 13 101 13 [1,5,12,8,0,2,0,11,10,9,4,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step433458 : Forces 13 101 16 [1,5,0,8,12,2,0,11,10,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433459 : Forces 13 101 16 [1,5,15,8,12,2,0,11,10,9,4,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step433460 : Forces 13 101 16 [1,5,0,8,12,2,15,11,10,9,4,3] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step407098 : Forces 13 101 15 [1,5,0,8,12,2,0,11,10,9,4,3] [] Required := by
  refine splitGap ?_ step433458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355418 : Forces 13 101 14 [1,5,0,8,12,2,0,11,10,9,4,3] [] Required := by
  refine advance 4 6 ?_ step407098
  decide +kernel

theorem step265677 : Forces 13 101 13 [1,5,0,8,12,2,0,11,10,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355418
  decide +kernel

theorem step265678 : Forces 13 101 13 [1,5,0,8,0,2,12,11,10,9,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step177779 : Forces 13 101 12 [1,5,0,8,0,2,0,11,10,9,4,3] [] Required := by
  refine splitGap ?_ step265675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265676⟩, True.intro⟩, step265677⟩, True.intro⟩, step265678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110705 : Forces 13 101 11 [1,5,0,8,0,2,0,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step177775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177776⟩, True.intro⟩, step177777⟩, True.intro⟩, step177778⟩, step177779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58371 : Forces 13 101 10 [1,5,0,8,0,2,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step110700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110701⟩, True.intro⟩, step110702⟩, True.intro⟩, step110703⟩, step110704⟩, step110705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26828 : Forces 13 101 9 [1,5,0,8,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step58365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58366⟩, True.intro⟩, step58367⟩, True.intro⟩, step58368⟩, step58369⟩, step58370⟩, step58371⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
