import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62887 : Forces 13 101 10 [1,3,0,0,0,0,6,0,0,8,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step62888 : Forces 13 101 10 [1,3,9,0,0,0,6,0,0,8,2,5] [] Required := by
  refine priced 10000 [(10000,p 0x94a46962108)] ?_
  decide +kernel

theorem step185633 : Forces 13 101 12 [1,3,0,9,0,0,6,0,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step185634 : Forces 13 101 12 [1,3,11,9,0,0,6,0,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step273909 : Forces 13 101 13 [1,3,0,9,11,0,6,0,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273910 : Forces 13 101 13 [1,3,12,9,11,0,6,0,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360450 : Forces 13 101 14 [1,3,0,9,11,12,6,0,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step360451 : Forces 13 101 14 [1,3,13,9,11,12,6,0,0,8,2,5] [] Required := by
  refine priced 3 [(1,p 0xba2420e)] ?_
  decide +kernel

theorem step409651 : Forces 13 101 15 [1,3,0,9,11,12,6,13,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409652 : Forces 13 101 15 [1,3,14,9,11,12,6,13,0,8,2,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step409653 : Forces 13 101 15 [1,3,0,9,11,12,6,13,14,8,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step360452 : Forces 13 101 14 [1,3,0,9,11,12,6,13,0,8,2,5] [] Required := by
  refine splitGap ?_ step409651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360453 : Forces 13 101 14 [1,3,0,9,11,12,6,0,13,8,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step273911 : Forces 13 101 13 [1,3,0,9,11,12,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step360450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360452⟩, step360453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360454 : Forces 13 101 14 [1,3,0,9,11,0,6,12,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360455 : Forces 13 101 14 [1,3,13,9,11,0,6,12,0,8,2,5] [] Required := by
  refine priced 5 [(1,p 0x1725281e318a),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step409654 : Forces 13 101 15 [1,3,0,9,11,13,6,12,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409655 : Forces 13 101 15 [1,3,14,9,11,13,6,12,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409656 : Forces 13 101 15 [1,3,0,9,11,13,6,12,14,8,2,5] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step360456 : Forces 13 101 14 [1,3,0,9,11,13,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step409654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409657 : Forces 13 101 15 [1,3,0,9,11,0,6,12,13,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409658 : Forces 13 101 15 [1,3,14,9,11,0,6,12,13,8,2,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409659 : Forces 13 101 15 [1,3,0,9,11,14,6,12,13,8,2,5] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step360457 : Forces 13 101 14 [1,3,0,9,11,0,6,12,13,8,2,5] [] Required := by
  refine splitGap ?_ step409657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409658⟩, True.intro⟩, True.intro⟩, step409659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273912 : Forces 13 101 13 [1,3,0,9,11,0,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step360454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360455⟩, True.intro⟩, True.intro⟩, step360456⟩, True.intro⟩, True.intro⟩, step360457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273913 : Forces 13 101 13 [1,3,0,9,11,0,6,0,12,8,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185635 : Forces 13 101 12 [1,3,0,9,11,0,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step273909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273910⟩, True.intro⟩, True.intro⟩, step273911⟩, True.intro⟩, step273912⟩, step273913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273914 : Forces 13 101 13 [1,3,0,9,0,11,6,0,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step273915 : Forces 13 101 13 [1,3,12,9,0,11,6,0,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360458 : Forces 13 101 14 [1,3,0,9,12,11,6,0,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step360459 : Forces 13 101 14 [1,3,13,9,12,11,6,0,0,8,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step409660 : Forces 13 101 15 [1,3,0,9,12,11,6,13,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409661 : Forces 13 101 15 [1,3,14,9,12,11,6,13,0,8,2,5] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step409662 : Forces 13 101 15 [1,3,0,9,12,11,6,13,14,8,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step360460 : Forces 13 101 14 [1,3,0,9,12,11,6,13,0,8,2,5] [] Required := by
  refine splitGap ?_ step409660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360461 : Forces 13 101 14 [1,3,0,9,12,11,6,0,13,8,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step273916 : Forces 13 101 13 [1,3,0,9,12,11,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step360458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360460⟩, step360461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360462 : Forces 13 101 14 [1,3,0,9,0,11,6,12,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360463 : Forces 13 101 14 [1,3,13,9,0,11,6,12,0,8,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step409663 : Forces 13 101 15 [1,3,0,9,13,11,6,12,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409664 : Forces 13 101 15 [1,3,14,9,13,11,6,12,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409665 : Forces 13 101 15 [1,3,0,9,13,11,6,12,14,8,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step360464 : Forces 13 101 14 [1,3,0,9,13,11,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step409663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409666 : Forces 13 101 15 [1,3,0,9,0,11,6,12,13,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409667 : Forces 13 101 15 [1,3,14,9,0,11,6,12,13,8,2,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409668 : Forces 13 101 15 [1,3,0,9,14,11,6,12,13,8,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step360465 : Forces 13 101 14 [1,3,0,9,0,11,6,12,13,8,2,5] [] Required := by
  refine splitGap ?_ step409666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409667⟩, True.intro⟩, step409668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273917 : Forces 13 101 13 [1,3,0,9,0,11,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step360462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360463⟩, True.intro⟩, step360464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360466 : Forces 13 101 14 [1,3,0,9,0,11,6,0,12,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step360467 : Forces 13 101 14 [1,3,13,9,0,11,6,0,12,8,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step360468 : Forces 13 101 14 [1,3,0,9,13,11,6,0,12,8,2,5] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step360469 : Forces 13 101 14 [1,3,0,9,0,11,6,13,12,8,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step273918 : Forces 13 101 13 [1,3,0,9,0,11,6,0,12,8,2,5] [] Required := by
  refine splitGap ?_ step360466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360467⟩, True.intro⟩, step360468⟩, True.intro⟩, True.intro⟩, step360469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185636 : Forces 13 101 12 [1,3,0,9,0,11,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step273914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273915⟩, True.intro⟩, step273916⟩, True.intro⟩, True.intro⟩, step273917⟩, step273918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273919 : Forces 13 101 13 [1,3,0,9,0,0,6,11,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step273920 : Forces 13 101 13 [1,3,12,9,0,0,6,11,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360470 : Forces 13 101 14 [1,3,0,9,12,0,6,11,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360471 : Forces 13 101 14 [1,3,13,9,12,0,6,11,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step409669 : Forces 13 101 15 [1,3,0,9,12,13,6,11,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409670 : Forces 13 101 15 [1,3,14,9,12,13,6,11,0,8,2,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409671 : Forces 13 101 15 [1,3,0,9,12,13,6,11,14,8,2,5] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step360472 : Forces 13 101 14 [1,3,0,9,12,13,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step409669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360473 : Forces 13 101 14 [1,3,0,9,12,0,6,11,13,8,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step273921 : Forces 13 101 13 [1,3,0,9,12,0,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step360470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360471⟩, True.intro⟩, True.intro⟩, step360472⟩, True.intro⟩, True.intro⟩, step360473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360474 : Forces 13 101 14 [1,3,0,9,0,12,6,11,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360475 : Forces 13 101 14 [1,3,13,9,0,12,6,11,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step409672 : Forces 13 101 15 [1,3,0,9,13,12,6,11,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409673 : Forces 13 101 15 [1,3,14,9,13,12,6,11,0,8,2,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409674 : Forces 13 101 15 [1,3,0,9,13,12,6,11,14,8,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step360476 : Forces 13 101 14 [1,3,0,9,13,12,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step409672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360477 : Forces 13 101 14 [1,3,0,9,0,12,6,11,13,8,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step273922 : Forces 13 101 13 [1,3,0,9,0,12,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step360474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360475⟩, True.intro⟩, step360476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273923 : Forces 13 101 13 [1,3,0,9,0,0,6,11,12,8,2,5] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step185637 : Forces 13 101 12 [1,3,0,9,0,0,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step273919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273920⟩, True.intro⟩, step273921⟩, step273922⟩, True.intro⟩, True.intro⟩, step273923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185638 : Forces 13 101 12 [1,3,0,9,0,0,6,0,11,8,2,5] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step116431 : Forces 13 101 11 [1,3,0,9,0,0,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step185633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185634⟩, True.intro⟩, step185635⟩, step185636⟩, True.intro⟩, step185637⟩, step185638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62889 : Forces 13 101 10 [1,3,0,9,0,0,6,0,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116431
  decide +kernel

theorem step185639 : Forces 13 101 12 [1,3,0,0,9,0,6,0,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step185640 : Forces 13 101 12 [1,3,11,0,9,0,6,0,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step273924 : Forces 13 101 13 [1,3,0,11,9,0,6,0,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273925 : Forces 13 101 13 [1,3,12,11,9,0,6,0,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step273926 : Forces 13 101 13 [1,3,0,11,9,12,6,0,0,8,2,5] [] Required := by
  refine priced 3 [(1,p 0xba2420e1c318818c2)] ?_
  decide +kernel

theorem step360478 : Forces 13 101 14 [1,3,0,11,9,0,6,12,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360479 : Forces 13 101 14 [1,3,13,11,9,0,6,12,0,8,2,5] [] Required := by
  refine priced 5 [(1,p 0x1725281e318a),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step409675 : Forces 13 101 15 [1,3,0,11,9,13,6,12,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409676 : Forces 13 101 15 [1,3,14,11,9,13,6,12,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409677 : Forces 13 101 15 [1,3,0,11,9,13,6,12,14,8,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step360480 : Forces 13 101 14 [1,3,0,11,9,13,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step409675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409678 : Forces 13 101 15 [1,3,0,11,9,0,6,12,13,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409679 : Forces 13 101 15 [1,3,14,11,9,0,6,12,13,8,2,5] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step409680 : Forces 13 101 15 [1,3,0,11,9,14,6,12,13,8,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step360481 : Forces 13 101 14 [1,3,0,11,9,0,6,12,13,8,2,5] [] Required := by
  refine splitGap ?_ step409678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409679⟩, True.intro⟩, True.intro⟩, step409680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273927 : Forces 13 101 13 [1,3,0,11,9,0,6,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step360478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360479⟩, True.intro⟩, True.intro⟩, step360480⟩, True.intro⟩, True.intro⟩, step360481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273928 : Forces 13 101 13 [1,3,0,11,9,0,6,0,12,8,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185641 : Forces 13 101 12 [1,3,0,11,9,0,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step273924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273925⟩, True.intro⟩, True.intro⟩, step273926⟩, True.intro⟩, step273927⟩, step273928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185642 : Forces 13 101 12 [1,3,0,0,9,11,6,0,0,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x2e890838b1c318818c2)] ?_
  decide +kernel

theorem step273929 : Forces 13 101 13 [1,3,0,0,9,0,6,11,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step273930 : Forces 13 101 13 [1,3,12,0,9,0,6,11,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360482 : Forces 13 101 14 [1,3,0,12,9,0,6,11,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360483 : Forces 13 101 14 [1,3,13,12,9,0,6,11,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step409681 : Forces 13 101 15 [1,3,0,12,9,13,6,11,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409682 : Forces 13 101 15 [1,3,14,12,9,13,6,11,0,8,2,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409683 : Forces 13 101 15 [1,3,0,12,9,13,6,11,14,8,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step360484 : Forces 13 101 14 [1,3,0,12,9,13,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step409681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360485 : Forces 13 101 14 [1,3,0,12,9,0,6,11,13,8,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step273931 : Forces 13 101 13 [1,3,0,12,9,0,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step360482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360483⟩, True.intro⟩, True.intro⟩, step360484⟩, True.intro⟩, True.intro⟩, step360485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273932 : Forces 13 101 13 [1,3,0,0,9,12,6,11,0,8,2,5] [] Required := by
  refine priced 5 [(1,p 0xb92940b1c318818c2),(1,p 0x94a448e18c4)] ?_
  decide +kernel

theorem step273933 : Forces 13 101 13 [1,3,0,0,9,0,6,11,12,8,2,5] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step185643 : Forces 13 101 12 [1,3,0,0,9,0,6,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step273929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273930⟩, step273931⟩, True.intro⟩, step273932⟩, True.intro⟩, True.intro⟩, step273933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185644 : Forces 13 101 12 [1,3,0,0,9,0,6,0,11,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116432 : Forces 13 101 11 [1,3,0,0,9,0,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step185639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185640⟩, step185641⟩, True.intro⟩, step185642⟩, True.intro⟩, step185643⟩, step185644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62890 : Forces 13 101 10 [1,3,0,0,9,0,6,0,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116432
  decide +kernel

theorem step62891 : Forces 13 101 10 [1,3,0,0,0,9,6,0,0,8,2,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62892 : Forces 13 101 10 [1,3,0,0,0,0,6,9,0,8,2,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62893 : Forces 13 101 10 [1,3,0,0,0,0,6,0,9,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29523 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step62887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62888⟩, step62889⟩, step62890⟩, step62891⟩, True.intro⟩, step62892⟩, step62893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29524 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step29525 : Forces 13 101 9 [1,3,8,0,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x65325282279a58841842082102),(2222,p 0x5d325282269a2108),(1111,p 0x5d325281e6962108),(1112,p 0x25291e6962108)] ?_
  decide +kernel

end Pure13L101
