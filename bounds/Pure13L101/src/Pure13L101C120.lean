import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23628 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23629 : Forces 13 101 9 [1,2,8,0,0,5,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52800 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52801 : Forces 13 101 10 [1,2,9,8,0,5,7,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169448 : Forces 13 101 12 [1,2,0,8,9,5,7,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169449 : Forces 13 101 12 [1,2,11,8,9,5,7,0,0,0,6,4] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step169450 : Forces 13 101 12 [1,2,0,8,9,5,7,11,0,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x32c96940949c4a4c34618830c2),(555,p 0xcaa4a5024418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step350505 : Forces 13 101 14 [1,2,0,8,9,5,7,0,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350506 : Forces 13 101 14 [1,2,13,8,9,5,7,0,11,0,6,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step350507 : Forces 13 101 14 [1,2,0,8,9,5,7,13,11,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x64c524529034618828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step432507 : Forces 13 101 16 [1,2,0,8,9,5,7,0,11,13,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432508 : Forces 13 101 16 [1,2,15,8,9,5,7,0,11,13,6,4] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step432509 : Forces 13 101 16 [1,2,0,8,9,5,7,15,11,13,6,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step404614 : Forces 13 101 15 [1,2,0,8,9,5,7,0,11,13,6,4] [] Required := by
  refine splitGap ?_ step432507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350508 : Forces 13 101 14 [1,2,0,8,9,5,7,0,11,13,6,4] [] Required := by
  refine advance 4 6 ?_ step404614
  decide +kernel

theorem step257027 : Forces 13 101 13 [1,2,0,8,9,5,7,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step350505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350507⟩, True.intro⟩, step350508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169451 : Forces 13 101 12 [1,2,0,8,9,5,7,0,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257027
  decide +kernel

theorem step169452 : Forces 13 101 12 [1,2,0,8,9,5,7,0,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103783 : Forces 13 101 11 [1,2,0,8,9,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169450⟩, step169451⟩, step169452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52802 : Forces 13 101 10 [1,2,0,8,9,5,7,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103783
  decide +kernel

theorem step169453 : Forces 13 101 12 [1,2,0,8,0,5,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169454 : Forces 13 101 12 [1,2,11,8,0,5,7,9,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step169455 : Forces 13 101 12 [1,2,0,8,11,5,7,9,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step350509 : Forces 13 101 14 [1,2,0,8,0,5,7,9,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350510 : Forces 13 101 14 [1,2,13,8,0,5,7,9,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350511 : Forces 13 101 14 [1,2,0,8,13,5,7,9,11,0,6,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step404615 : Forces 13 101 15 [1,2,0,8,0,5,7,9,11,13,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404616 : Forces 13 101 15 [1,2,14,8,0,5,7,9,11,13,6,4] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step404617 : Forces 13 101 15 [1,2,0,8,14,5,7,9,11,13,6,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step350512 : Forces 13 101 14 [1,2,0,8,0,5,7,9,11,13,6,4] [] Required := by
  refine splitGap ?_ step404615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404616⟩, True.intro⟩, step404617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257028 : Forces 13 101 13 [1,2,0,8,0,5,7,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step350509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350510⟩, True.intro⟩, step350511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169456 : Forces 13 101 12 [1,2,0,8,0,5,7,9,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257028
  decide +kernel

theorem step169457 : Forces 13 101 12 [1,2,0,8,0,5,7,9,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103784 : Forces 13 101 11 [1,2,0,8,0,5,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169454⟩, True.intro⟩, step169455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169456⟩, step169457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52803 : Forces 13 101 10 [1,2,0,8,0,5,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103784
  decide +kernel

theorem step169458 : Forces 13 101 12 [1,2,0,8,0,5,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169459 : Forces 13 101 12 [1,2,11,8,0,5,7,0,9,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step350513 : Forces 13 101 14 [1,2,0,8,11,5,7,0,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350514 : Forces 13 101 14 [1,2,13,8,11,5,7,0,9,0,6,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step404618 : Forces 13 101 15 [1,2,0,8,11,5,7,13,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404619 : Forces 13 101 15 [1,2,14,8,11,5,7,13,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step404620 : Forces 13 101 15 [1,2,0,8,11,5,7,13,9,14,6,4] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step350515 : Forces 13 101 14 [1,2,0,8,11,5,7,13,9,0,6,4] [] Required := by
  refine splitGap ?_ step404618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350516 : Forces 13 101 14 [1,2,0,8,11,5,7,0,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257029 : Forces 13 101 13 [1,2,0,8,11,5,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step350513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350515⟩, True.intro⟩, step350516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169460 : Forces 13 101 12 [1,2,0,8,11,5,7,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257029
  decide +kernel

theorem step350517 : Forces 13 101 14 [1,2,0,8,0,5,7,11,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350518 : Forces 13 101 14 [1,2,13,8,0,5,7,11,9,0,6,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step350519 : Forces 13 101 14 [1,2,0,8,13,5,7,11,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350520 : Forces 13 101 14 [1,2,0,8,0,5,7,11,9,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257030 : Forces 13 101 13 [1,2,0,8,0,5,7,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step350517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350518⟩, True.intro⟩, step350519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169461 : Forces 13 101 12 [1,2,0,8,0,5,7,11,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257030
  decide +kernel

theorem step350521 : Forces 13 101 14 [1,2,0,8,0,5,7,0,9,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350522 : Forces 13 101 14 [1,2,13,8,0,5,7,0,9,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step350523 : Forces 13 101 14 [1,2,0,8,13,5,7,0,9,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step350524 : Forces 13 101 14 [1,2,0,8,0,5,7,13,9,11,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step257031 : Forces 13 101 13 [1,2,0,8,0,5,7,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step350521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350522⟩, True.intro⟩, step350523⟩, True.intro⟩, True.intro⟩, step350524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169462 : Forces 13 101 12 [1,2,0,8,0,5,7,0,9,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257031
  decide +kernel

theorem step103785 : Forces 13 101 11 [1,2,0,8,0,5,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169459⟩, True.intro⟩, step169460⟩, True.intro⟩, True.intro⟩, step169461⟩, True.intro⟩, step169462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52804 : Forces 13 101 10 [1,2,0,8,0,5,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103785
  decide +kernel

theorem step169463 : Forces 13 101 12 [1,2,0,8,0,5,7,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169464 : Forces 13 101 12 [1,2,11,8,0,5,7,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step169465 : Forces 13 101 12 [1,2,0,8,11,5,7,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350525 : Forces 13 101 14 [1,2,0,8,0,5,7,11,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350526 : Forces 13 101 14 [1,2,13,8,0,5,7,11,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350527 : Forces 13 101 14 [1,2,0,8,13,5,7,11,0,9,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step404621 : Forces 13 101 15 [1,2,0,8,0,5,7,11,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404622 : Forces 13 101 15 [1,2,14,8,0,5,7,11,13,9,6,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step404623 : Forces 13 101 15 [1,2,0,8,14,5,7,11,13,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step350528 : Forces 13 101 14 [1,2,0,8,0,5,7,11,13,9,6,4] [] Required := by
  refine splitGap ?_ step404621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404622⟩, True.intro⟩, step404623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257032 : Forces 13 101 13 [1,2,0,8,0,5,7,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step350525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350526⟩, True.intro⟩, step350527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169466 : Forces 13 101 12 [1,2,0,8,0,5,7,11,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step257032
  decide +kernel

theorem step350529 : Forces 13 101 14 [1,2,0,8,0,5,7,0,11,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350530 : Forces 13 101 14 [1,2,13,8,0,5,7,0,11,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350531 : Forces 13 101 14 [1,2,0,8,13,5,7,0,11,9,6,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step350532 : Forces 13 101 14 [1,2,0,8,0,5,7,13,11,9,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step257033 : Forces 13 101 13 [1,2,0,8,0,5,7,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step350529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350530⟩, True.intro⟩, step350531⟩, True.intro⟩, True.intro⟩, step350532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169467 : Forces 13 101 12 [1,2,0,8,0,5,7,0,11,9,6,4] [] Required := by
  refine advance 5 7 ?_ step257033
  decide +kernel

theorem step103786 : Forces 13 101 11 [1,2,0,8,0,5,7,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step169463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169464⟩, True.intro⟩, step169465⟩, True.intro⟩, True.intro⟩, step169466⟩, step169467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52805 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103786
  decide +kernel

theorem step23630 : Forces 13 101 9 [1,2,0,8,0,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52801⟩, True.intro⟩, step52802⟩, True.intro⟩, True.intro⟩, step52803⟩, step52804⟩, step52805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52806 : Forces 13 101 10 [1,2,0,0,8,5,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step52807 : Forces 13 101 10 [1,2,9,0,8,5,7,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52808 : Forces 13 101 10 [1,2,0,9,8,5,7,0,0,0,6,4] [] Required := by
  refine priced 16 [(1,p 0xcb2a928389418420a34518828c2),(1,p 0x6574c841c420c24418820c2),(4,p 0xaa64210)] ?_
  decide +kernel

theorem step52809 : Forces 13 101 10 [1,2,0,0,8,5,7,9,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169468 : Forces 13 101 12 [1,2,0,0,8,5,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169469 : Forces 13 101 12 [1,2,11,0,8,5,7,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step404624 : Forces 13 101 15 [1,2,0,11,8,5,7,0,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step404625 : Forces 13 101 15 [1,2,14,11,8,5,7,0,9,0,6,4] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step432510 : Forces 13 101 16 [1,2,0,11,8,5,7,14,9,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432511 : Forces 13 101 16 [1,2,15,11,8,5,7,14,9,0,6,4] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step432512 : Forces 13 101 16 [1,2,0,11,8,5,7,14,9,15,6,4] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step404626 : Forces 13 101 15 [1,2,0,11,8,5,7,14,9,0,6,4] [] Required := by
  refine splitGap ?_ step432510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404627 : Forces 13 101 15 [1,2,0,11,8,5,7,0,9,14,6,4] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step350533 : Forces 13 101 14 [1,2,0,11,8,5,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step404624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404626⟩, True.intro⟩, step404627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257034 : Forces 13 101 13 [1,2,0,11,8,5,7,0,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step350533
  decide +kernel

theorem step169470 : Forces 13 101 12 [1,2,0,11,8,5,7,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257034
  decide +kernel

theorem step169471 : Forces 13 101 12 [1,2,0,0,8,5,7,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169472 : Forces 13 101 12 [1,2,0,0,8,5,7,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step103787 : Forces 13 101 11 [1,2,0,0,8,5,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169469⟩, step169470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169471⟩, True.intro⟩, step169472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52810 : Forces 13 101 10 [1,2,0,0,8,5,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103787
  decide +kernel

theorem step52811 : Forces 13 101 10 [1,2,0,0,8,5,7,0,0,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step23631 : Forces 13 101 9 [1,2,0,0,8,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52807⟩, step52808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52809⟩, step52810⟩, step52811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52812 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step52813 : Forces 13 101 10 [1,2,9,0,0,5,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169473 : Forces 13 101 12 [1,2,0,9,0,5,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169474 : Forces 13 101 12 [1,2,11,9,0,5,7,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step169475 : Forces 13 101 12 [1,2,0,9,11,5,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step350534 : Forces 13 101 14 [1,2,0,9,0,5,7,8,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350535 : Forces 13 101 14 [1,2,13,9,0,5,7,8,11,0,6,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step350536 : Forces 13 101 14 [1,2,0,9,13,5,7,8,11,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x64c524529024418820c2),(555,p 0x32629224418820c2),(556,p 0x325a9224418820c2)] ?_
  decide +kernel

theorem step350537 : Forces 13 101 14 [1,2,0,9,0,5,7,8,11,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step257035 : Forces 13 101 13 [1,2,0,9,0,5,7,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step350534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350535⟩, True.intro⟩, step350536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169476 : Forces 13 101 12 [1,2,0,9,0,5,7,8,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257035
  decide +kernel

theorem step350538 : Forces 13 101 14 [1,2,0,9,0,5,7,8,0,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350539 : Forces 13 101 14 [1,2,13,9,0,5,7,8,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step404628 : Forces 13 101 15 [1,2,0,9,13,5,7,8,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404629 : Forces 13 101 15 [1,2,14,9,13,5,7,8,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404630 : Forces 13 101 15 [1,2,0,9,13,5,7,8,14,11,6,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step350540 : Forces 13 101 14 [1,2,0,9,13,5,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step404628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350541 : Forces 13 101 14 [1,2,0,9,0,5,7,8,13,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step257036 : Forces 13 101 13 [1,2,0,9,0,5,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step350538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350539⟩, True.intro⟩, step350540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169477 : Forces 13 101 12 [1,2,0,9,0,5,7,8,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257036
  decide +kernel

theorem step103788 : Forces 13 101 11 [1,2,0,9,0,5,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169474⟩, True.intro⟩, step169475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169476⟩, step169477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52814 : Forces 13 101 10 [1,2,0,9,0,5,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103788
  decide +kernel

theorem step52815 : Forces 13 101 10 [1,2,0,0,9,5,7,8,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step52816 : Forces 13 101 10 [1,2,0,0,0,5,7,8,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step52817 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23632 : Forces 13 101 9 [1,2,0,0,0,5,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step52812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52813⟩, step52814⟩, step52815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52816⟩, step52817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52818 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52819 : Forces 13 101 10 [1,2,9,0,0,5,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169478 : Forces 13 101 12 [1,2,0,9,0,5,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169479 : Forces 13 101 12 [1,2,11,9,0,5,7,0,8,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step350542 : Forces 13 101 14 [1,2,0,9,11,5,7,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350543 : Forces 13 101 14 [1,2,13,9,11,5,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step350544 : Forces 13 101 14 [1,2,0,9,11,5,7,13,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350545 : Forces 13 101 14 [1,2,0,9,11,5,7,0,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257037 : Forces 13 101 13 [1,2,0,9,11,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350544⟩, True.intro⟩, step350545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169480 : Forces 13 101 12 [1,2,0,9,11,5,7,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257037
  decide +kernel

theorem step350546 : Forces 13 101 14 [1,2,0,9,0,5,7,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350547 : Forces 13 101 14 [1,2,13,9,0,5,7,11,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step350548 : Forces 13 101 14 [1,2,0,9,13,5,7,11,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350549 : Forces 13 101 14 [1,2,0,9,0,5,7,11,8,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257038 : Forces 13 101 13 [1,2,0,9,0,5,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step350546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350547⟩, True.intro⟩, step350548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169481 : Forces 13 101 12 [1,2,0,9,0,5,7,11,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257038
  decide +kernel

theorem step350550 : Forces 13 101 14 [1,2,0,9,0,5,7,0,8,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350551 : Forces 13 101 14 [1,2,13,9,0,5,7,0,8,11,6,4] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step350552 : Forces 13 101 14 [1,2,0,9,13,5,7,0,8,11,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step350553 : Forces 13 101 14 [1,2,0,9,0,5,7,13,8,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step257039 : Forces 13 101 13 [1,2,0,9,0,5,7,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step350550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350551⟩, True.intro⟩, step350552⟩, True.intro⟩, True.intro⟩, step350553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169482 : Forces 13 101 12 [1,2,0,9,0,5,7,0,8,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257039
  decide +kernel

theorem step103789 : Forces 13 101 11 [1,2,0,9,0,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169479⟩, True.intro⟩, step169480⟩, True.intro⟩, True.intro⟩, step169481⟩, True.intro⟩, step169482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52820 : Forces 13 101 10 [1,2,0,9,0,5,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103789
  decide +kernel

theorem step169483 : Forces 13 101 12 [1,2,0,0,9,5,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169484 : Forces 13 101 12 [1,2,11,0,9,5,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step350554 : Forces 13 101 14 [1,2,0,11,9,5,7,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350555 : Forces 13 101 14 [1,2,13,11,9,5,7,0,8,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step350556 : Forces 13 101 14 [1,2,0,11,9,5,7,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step350557 : Forces 13 101 14 [1,2,0,11,9,5,7,0,8,13,6,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step257040 : Forces 13 101 13 [1,2,0,11,9,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350556⟩, True.intro⟩, step350557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169485 : Forces 13 101 12 [1,2,0,11,9,5,7,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257040
  decide +kernel

theorem step350558 : Forces 13 101 14 [1,2,0,0,9,5,7,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350559 : Forces 13 101 14 [1,2,13,0,9,5,7,11,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step350560 : Forces 13 101 14 [1,2,0,13,9,5,7,11,8,0,6,4] [] Required := by
  refine priced 10005 [(500,p 0x326292314818a38c518528a3c718838c2),(167,p 0x19314918a40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step350561 : Forces 13 101 14 [1,2,0,0,9,5,7,11,8,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257041 : Forces 13 101 13 [1,2,0,0,9,5,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step350558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350559⟩, step350560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169486 : Forces 13 101 12 [1,2,0,0,9,5,7,11,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257041
  decide +kernel

theorem step169487 : Forces 13 101 12 [1,2,0,0,9,5,7,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103790 : Forces 13 101 11 [1,2,0,0,9,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169484⟩, step169485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169486⟩, True.intro⟩, step169487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52821 : Forces 13 101 10 [1,2,0,0,9,5,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103790
  decide +kernel

theorem step169488 : Forces 13 101 12 [1,2,0,0,0,5,7,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step169489 : Forces 13 101 12 [1,2,11,0,0,5,7,9,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step169490 : Forces 13 101 12 [1,2,0,11,0,5,7,9,8,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step169491 : Forces 13 101 12 [1,2,0,0,11,5,7,9,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169492 : Forces 13 101 12 [1,2,0,0,0,5,7,9,8,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103791 : Forces 13 101 11 [1,2,0,0,0,5,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169489⟩, step169490⟩, step169491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52822 : Forces 13 101 10 [1,2,0,0,0,5,7,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103791
  decide +kernel

theorem step169493 : Forces 13 101 12 [1,2,0,0,0,5,7,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step169494 : Forces 13 101 12 [1,2,11,0,0,5,7,0,8,9,6,4] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step169495 : Forces 13 101 12 [1,2,0,11,0,5,7,0,8,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step169496 : Forces 13 101 12 [1,2,0,0,11,5,7,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169497 : Forces 13 101 12 [1,2,0,0,0,5,7,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103792 : Forces 13 101 11 [1,2,0,0,0,5,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169494⟩, step169495⟩, step169496⟩, True.intro⟩, True.intro⟩, step169497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52823 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103792
  decide +kernel

theorem step23633 : Forces 13 101 9 [1,2,0,0,0,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step52818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52819⟩, step52820⟩, step52821⟩, True.intro⟩, True.intro⟩, step52822⟩, True.intro⟩, step52823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52824 : Forces 13 101 10 [1,2,0,0,0,5,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step52825 : Forces 13 101 10 [1,2,9,0,0,5,7,0,0,8,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169498 : Forces 13 101 12 [1,2,0,9,0,5,7,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169499 : Forces 13 101 12 [1,2,11,9,0,5,7,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350562 : Forces 13 101 14 [1,2,0,9,11,5,7,0,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step350563 : Forces 13 101 14 [1,2,13,9,11,5,7,0,0,8,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step350564 : Forces 13 101 14 [1,2,0,9,11,5,7,13,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step432513 : Forces 13 101 16 [1,2,0,9,11,5,7,0,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432514 : Forces 13 101 16 [1,2,15,9,11,5,7,0,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432515 : Forces 13 101 16 [1,2,0,9,11,5,7,15,13,8,6,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step404631 : Forces 13 101 15 [1,2,0,9,11,5,7,0,13,8,6,4] [] Required := by
  refine splitGap ?_ step432513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350565 : Forces 13 101 14 [1,2,0,9,11,5,7,0,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404631
  decide +kernel

theorem step257042 : Forces 13 101 13 [1,2,0,9,11,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step350562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350564⟩, step350565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169500 : Forces 13 101 12 [1,2,0,9,11,5,7,0,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step257042
  decide +kernel

theorem step169501 : Forces 13 101 12 [1,2,0,9,0,5,7,11,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step350566 : Forces 13 101 14 [1,2,0,9,0,5,7,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350567 : Forces 13 101 14 [1,2,13,9,0,5,7,0,11,8,6,4] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step350568 : Forces 13 101 14 [1,2,0,9,13,5,7,0,11,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step350569 : Forces 13 101 14 [1,2,0,9,0,5,7,13,11,8,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step257043 : Forces 13 101 13 [1,2,0,9,0,5,7,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step350566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350567⟩, True.intro⟩, step350568⟩, True.intro⟩, True.intro⟩, step350569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169502 : Forces 13 101 12 [1,2,0,9,0,5,7,0,11,8,6,4] [] Required := by
  refine advance 5 7 ?_ step257043
  decide +kernel

theorem step103793 : Forces 13 101 11 [1,2,0,9,0,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step169498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169499⟩, True.intro⟩, step169500⟩, True.intro⟩, True.intro⟩, step169501⟩, step169502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52826 : Forces 13 101 10 [1,2,0,9,0,5,7,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103793
  decide +kernel

theorem step52827 : Forces 13 101 10 [1,2,0,0,9,5,7,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step169503 : Forces 13 101 12 [1,2,0,0,0,5,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step169504 : Forces 13 101 12 [1,2,11,0,0,5,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350570 : Forces 13 101 14 [1,2,0,11,0,5,7,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350571 : Forces 13 101 14 [1,2,13,11,0,5,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350572 : Forces 13 101 14 [1,2,0,11,13,5,7,9,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step350573 : Forces 13 101 14 [1,2,0,11,0,5,7,9,13,8,6,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step257044 : Forces 13 101 13 [1,2,0,11,0,5,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step350570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350571⟩, True.intro⟩, step350572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169505 : Forces 13 101 12 [1,2,0,11,0,5,7,9,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step257044
  decide +kernel

theorem step169506 : Forces 13 101 12 [1,2,0,0,11,5,7,9,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169507 : Forces 13 101 12 [1,2,0,0,0,5,7,9,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step103794 : Forces 13 101 11 [1,2,0,0,0,5,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step169503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169504⟩, step169505⟩, step169506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52828 : Forces 13 101 10 [1,2,0,0,0,5,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103794
  decide +kernel

theorem step169508 : Forces 13 101 12 [1,2,0,0,0,5,7,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step169509 : Forces 13 101 12 [1,2,11,0,0,5,7,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169510 : Forces 13 101 12 [1,2,0,11,0,5,7,0,9,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step169511 : Forces 13 101 12 [1,2,0,0,11,5,7,0,9,8,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169512 : Forces 13 101 12 [1,2,0,0,0,5,7,11,9,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step103795 : Forces 13 101 11 [1,2,0,0,0,5,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step169508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169509⟩, step169510⟩, step169511⟩, True.intro⟩, True.intro⟩, step169512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52829 : Forces 13 101 10 [1,2,0,0,0,5,7,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103795
  decide +kernel

theorem step23634 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step52824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52825⟩, step52826⟩, step52827⟩, True.intro⟩, True.intro⟩, step52828⟩, step52829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10825 : Forces 13 101 8 [1,2,0,0,0,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23629⟩, step23630⟩, step23631⟩, True.intro⟩, True.intro⟩, step23632⟩, step23633⟩, step23634⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
