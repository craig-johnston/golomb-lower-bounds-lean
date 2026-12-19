import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95208 : Forces 13 101 10 [3,1,0,7,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95209 : Forces 13 101 10 [3,1,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step159577 : Forces 13 101 11 [3,1,0,7,9,5,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step159578 : Forces 13 101 11 [3,1,10,7,9,5,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243591 : Forces 13 101 12 [3,1,0,7,9,5,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243592 : Forces 13 101 12 [3,1,11,7,9,5,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step243593 : Forces 13 101 12 [3,1,0,7,9,5,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step339450 : Forces 13 101 13 [3,1,0,7,9,5,10,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339451 : Forces 13 101 13 [3,1,12,7,9,5,10,0,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step398669 : Forces 13 101 14 [3,1,0,7,9,5,10,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398670 : Forces 13 101 14 [3,1,13,7,9,5,10,12,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step398671 : Forces 13 101 14 [3,1,0,7,9,5,10,12,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step339452 : Forces 13 101 13 [3,1,0,7,9,5,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step398669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339453 : Forces 13 101 13 [3,1,0,7,9,5,10,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step243594 : Forces 13 101 12 [3,1,0,7,9,5,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step339450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339452⟩, True.intro⟩, step339453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339454 : Forces 13 101 13 [3,1,0,7,9,5,10,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step339455 : Forces 13 101 13 [3,1,12,7,9,5,10,0,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step398672 : Forces 13 101 14 [3,1,0,7,9,5,10,12,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398673 : Forces 13 101 14 [3,1,13,7,9,5,10,12,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398674 : Forces 13 101 14 [3,1,0,7,9,5,10,12,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step339456 : Forces 13 101 13 [3,1,0,7,9,5,10,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step398672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339457 : Forces 13 101 13 [3,1,0,7,9,5,10,0,12,11,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step243595 : Forces 13 101 12 [3,1,0,7,9,5,10,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step339454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339456⟩, step339457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159579 : Forces 13 101 11 [3,1,0,7,9,5,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243593⟩, step243594⟩, step243595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243596 : Forces 13 101 12 [3,1,0,7,9,5,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243597 : Forces 13 101 12 [3,1,11,7,9,5,0,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step243598 : Forces 13 101 12 [3,1,0,7,9,5,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step243599 : Forces 13 101 12 [3,1,0,7,9,5,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step339458 : Forces 13 101 13 [3,1,0,7,9,5,0,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339459 : Forces 13 101 13 [3,1,12,7,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339460 : Forces 13 101 13 [3,1,0,7,9,5,12,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step398675 : Forces 13 101 14 [3,1,0,7,9,5,0,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398676 : Forces 13 101 14 [3,1,13,7,9,5,0,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398677 : Forces 13 101 14 [3,1,0,7,9,5,13,10,12,11,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step339461 : Forces 13 101 13 [3,1,0,7,9,5,0,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step398675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243600 : Forces 13 101 12 [3,1,0,7,9,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step339458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339460⟩, True.intro⟩, step339461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159580 : Forces 13 101 11 [3,1,0,7,9,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243598⟩, True.intro⟩, step243599⟩, step243600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243601 : Forces 13 101 12 [3,1,0,7,9,5,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243602 : Forces 13 101 12 [3,1,11,7,9,5,0,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step243603 : Forces 13 101 12 [3,1,0,7,9,5,11,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step243604 : Forces 13 101 12 [3,1,0,7,9,5,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step243605 : Forces 13 101 12 [3,1,0,7,9,5,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step159581 : Forces 13 101 11 [3,1,0,7,9,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243603⟩, step243604⟩, True.intro⟩, step243605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159582 : Forces 13 101 11 [3,1,0,7,9,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step95210 : Forces 13 101 10 [3,1,0,7,9,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159579⟩, step159580⟩, step159581⟩, step159582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159583 : Forces 13 101 11 [3,1,0,7,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159584 : Forces 13 101 11 [3,1,10,7,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step243606 : Forces 13 101 12 [3,1,0,7,10,5,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243607 : Forces 13 101 12 [3,1,11,7,10,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339462 : Forces 13 101 13 [3,1,0,7,10,5,9,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339463 : Forces 13 101 13 [3,1,12,7,10,5,9,11,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step398678 : Forces 13 101 14 [3,1,0,7,10,5,9,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398679 : Forces 13 101 14 [3,1,13,7,10,5,9,11,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398680 : Forces 13 101 14 [3,1,0,7,10,5,9,11,12,13,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step339464 : Forces 13 101 13 [3,1,0,7,10,5,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step398678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339465 : Forces 13 101 13 [3,1,0,7,10,5,9,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243608 : Forces 13 101 12 [3,1,0,7,10,5,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step339462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339464⟩, step339465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339466 : Forces 13 101 13 [3,1,0,7,10,5,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339467 : Forces 13 101 13 [3,1,12,7,10,5,9,0,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step398681 : Forces 13 101 14 [3,1,0,7,10,5,9,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398682 : Forces 13 101 14 [3,1,13,7,10,5,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step398683 : Forces 13 101 14 [3,1,0,7,10,5,9,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339468 : Forces 13 101 13 [3,1,0,7,10,5,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step398681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339469 : Forces 13 101 13 [3,1,0,7,10,5,9,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step243609 : Forces 13 101 12 [3,1,0,7,10,5,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step339466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339468⟩, True.intro⟩, step339469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243610 : Forces 13 101 12 [3,1,0,7,10,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159585 : Forces 13 101 11 [3,1,0,7,10,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243608⟩, step243609⟩, step243610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243611 : Forces 13 101 12 [3,1,0,7,0,5,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243612 : Forces 13 101 12 [3,1,11,7,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step339470 : Forces 13 101 13 [3,1,0,7,11,5,9,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339471 : Forces 13 101 13 [3,1,12,7,11,5,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step398684 : Forces 13 101 14 [3,1,0,7,11,5,9,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398685 : Forces 13 101 14 [3,1,13,7,11,5,9,10,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step398686 : Forces 13 101 14 [3,1,0,7,11,5,9,10,12,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339472 : Forces 13 101 13 [3,1,0,7,11,5,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step398684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339473 : Forces 13 101 13 [3,1,0,7,11,5,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243613 : Forces 13 101 12 [3,1,0,7,11,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step339470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339472⟩, step339473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339474 : Forces 13 101 13 [3,1,0,7,0,5,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339475 : Forces 13 101 13 [3,1,12,7,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step339476 : Forces 13 101 13 [3,1,0,7,12,5,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step398687 : Forces 13 101 14 [3,1,0,7,0,5,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398688 : Forces 13 101 14 [3,1,13,7,0,5,9,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step398689 : Forces 13 101 14 [3,1,0,7,13,5,9,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339477 : Forces 13 101 13 [3,1,0,7,0,5,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step398687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398688⟩, True.intro⟩, step398689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243614 : Forces 13 101 12 [3,1,0,7,0,5,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step339474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339475⟩, True.intro⟩, step339476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243615 : Forces 13 101 12 [3,1,0,7,0,5,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159586 : Forces 13 101 11 [3,1,0,7,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243612⟩, True.intro⟩, step243613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243614⟩, step243615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243616 : Forces 13 101 12 [3,1,0,7,0,5,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243617 : Forces 13 101 12 [3,1,11,7,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step339478 : Forces 13 101 13 [3,1,0,7,11,5,9,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339479 : Forces 13 101 13 [3,1,12,7,11,5,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398690 : Forces 13 101 14 [3,1,0,7,11,5,9,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398691 : Forces 13 101 14 [3,1,13,7,11,5,9,12,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step398692 : Forces 13 101 14 [3,1,0,7,11,5,9,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339480 : Forces 13 101 13 [3,1,0,7,11,5,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step398690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339481 : Forces 13 101 13 [3,1,0,7,11,5,9,0,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243618 : Forces 13 101 12 [3,1,0,7,11,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step339478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339480⟩, True.intro⟩, step339481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339482 : Forces 13 101 13 [3,1,0,7,0,5,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339483 : Forces 13 101 13 [3,1,12,7,0,5,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step398693 : Forces 13 101 14 [3,1,0,7,12,5,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398694 : Forces 13 101 14 [3,1,13,7,12,5,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398695 : Forces 13 101 14 [3,1,0,7,12,5,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339484 : Forces 13 101 13 [3,1,0,7,12,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step398693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339485 : Forces 13 101 13 [3,1,0,7,0,5,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243619 : Forces 13 101 12 [3,1,0,7,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step339482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339483⟩, True.intro⟩, step339484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339486 : Forces 13 101 13 [3,1,0,7,0,5,9,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339487 : Forces 13 101 13 [3,1,12,7,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339488 : Forces 13 101 13 [3,1,0,7,12,5,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step339489 : Forces 13 101 13 [3,1,0,7,0,5,9,12,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step243620 : Forces 13 101 12 [3,1,0,7,0,5,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step339486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339487⟩, True.intro⟩, step339488⟩, True.intro⟩, True.intro⟩, step339489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159587 : Forces 13 101 11 [3,1,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243617⟩, True.intro⟩, step243618⟩, True.intro⟩, True.intro⟩, step243619⟩, True.intro⟩, step243620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243621 : Forces 13 101 12 [3,1,0,7,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243622 : Forces 13 101 12 [3,1,11,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step243623 : Forces 13 101 12 [3,1,0,7,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step339490 : Forces 13 101 13 [3,1,0,7,0,5,9,11,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339491 : Forces 13 101 13 [3,1,12,7,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step398696 : Forces 13 101 14 [3,1,0,7,12,5,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398697 : Forces 13 101 14 [3,1,13,7,12,5,9,11,0,10,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398698 : Forces 13 101 14 [3,1,0,7,12,5,9,11,13,10,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step339492 : Forces 13 101 13 [3,1,0,7,12,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step398696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398699 : Forces 13 101 14 [3,1,0,7,0,5,9,11,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398700 : Forces 13 101 14 [3,1,13,7,0,5,9,11,12,10,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398701 : Forces 13 101 14 [3,1,0,7,13,5,9,11,12,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step339493 : Forces 13 101 13 [3,1,0,7,0,5,9,11,12,10,6,2] [] Required := by
  refine splitGap ?_ step398699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398700⟩, True.intro⟩, step398701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243624 : Forces 13 101 12 [3,1,0,7,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step339490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339491⟩, True.intro⟩, step339492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339494 : Forces 13 101 13 [3,1,0,7,0,5,9,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339495 : Forces 13 101 13 [3,1,12,7,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step398702 : Forces 13 101 14 [3,1,0,7,12,5,9,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398703 : Forces 13 101 14 [3,1,13,7,12,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step398704 : Forces 13 101 14 [3,1,0,7,12,5,9,13,11,10,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step339496 : Forces 13 101 13 [3,1,0,7,12,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step398702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339497 : Forces 13 101 13 [3,1,0,7,0,5,9,12,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step243625 : Forces 13 101 12 [3,1,0,7,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step339494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339495⟩, True.intro⟩, step339496⟩, True.intro⟩, True.intro⟩, step339497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159588 : Forces 13 101 11 [3,1,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step243621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243622⟩, True.intro⟩, step243623⟩, True.intro⟩, True.intro⟩, step243624⟩, step243625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95211 : Forces 13 101 10 [3,1,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159584⟩, True.intro⟩, step159585⟩, True.intro⟩, True.intro⟩, step159586⟩, step159587⟩, step159588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159589 : Forces 13 101 11 [3,1,0,7,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159590 : Forces 13 101 11 [3,1,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step243626 : Forces 13 101 12 [3,1,0,7,10,5,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243627 : Forces 13 101 12 [3,1,11,7,10,5,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339498 : Forces 13 101 13 [3,1,0,7,10,5,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339499 : Forces 13 101 13 [3,1,12,7,10,5,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step398705 : Forces 13 101 14 [3,1,0,7,10,5,11,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398706 : Forces 13 101 14 [3,1,13,7,10,5,11,9,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398707 : Forces 13 101 14 [3,1,0,7,10,5,11,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339500 : Forces 13 101 13 [3,1,0,7,10,5,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step398705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339501 : Forces 13 101 13 [3,1,0,7,10,5,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243628 : Forces 13 101 12 [3,1,0,7,10,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step339498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339500⟩, step339501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339502 : Forces 13 101 13 [3,1,0,7,10,5,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339503 : Forces 13 101 13 [3,1,12,7,10,5,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step339504 : Forces 13 101 13 [3,1,0,7,10,5,12,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step339505 : Forces 13 101 13 [3,1,0,7,10,5,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243629 : Forces 13 101 12 [3,1,0,7,10,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step339502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339504⟩, True.intro⟩, True.intro⟩, step339505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243630 : Forces 13 101 12 [3,1,0,7,10,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159591 : Forces 13 101 11 [3,1,0,7,10,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243628⟩, True.intro⟩, step243629⟩, step243630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243631 : Forces 13 101 12 [3,1,0,7,0,5,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243632 : Forces 13 101 12 [3,1,11,7,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step339506 : Forces 13 101 13 [3,1,0,7,11,5,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339507 : Forces 13 101 13 [3,1,12,7,11,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step398708 : Forces 13 101 14 [3,1,0,7,11,5,10,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398709 : Forces 13 101 14 [3,1,13,7,11,5,10,9,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398710 : Forces 13 101 14 [3,1,0,7,11,5,10,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339508 : Forces 13 101 13 [3,1,0,7,11,5,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step398708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339509 : Forces 13 101 13 [3,1,0,7,11,5,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243633 : Forces 13 101 12 [3,1,0,7,11,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step339506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339508⟩, step339509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339510 : Forces 13 101 13 [3,1,0,7,0,5,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339511 : Forces 13 101 13 [3,1,12,7,0,5,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step339512 : Forces 13 101 13 [3,1,0,7,12,5,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step339513 : Forces 13 101 13 [3,1,0,7,0,5,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243634 : Forces 13 101 12 [3,1,0,7,0,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step339510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339511⟩, True.intro⟩, step339512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243635 : Forces 13 101 12 [3,1,0,7,0,5,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159592 : Forces 13 101 11 [3,1,0,7,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243632⟩, True.intro⟩, step243633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243634⟩, step243635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243636 : Forces 13 101 12 [3,1,0,7,0,5,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243637 : Forces 13 101 12 [3,1,11,7,0,5,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step339514 : Forces 13 101 13 [3,1,0,7,11,5,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339515 : Forces 13 101 13 [3,1,12,7,11,5,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step398711 : Forces 13 101 14 [3,1,0,7,11,5,12,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398712 : Forces 13 101 14 [3,1,13,7,11,5,12,9,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step398713 : Forces 13 101 14 [3,1,0,7,11,5,12,9,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339516 : Forces 13 101 13 [3,1,0,7,11,5,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339517 : Forces 13 101 13 [3,1,0,7,11,5,0,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243638 : Forces 13 101 12 [3,1,0,7,11,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step339514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339516⟩, True.intro⟩, True.intro⟩, step339517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339518 : Forces 13 101 13 [3,1,0,7,0,5,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339519 : Forces 13 101 13 [3,1,12,7,0,5,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step339520 : Forces 13 101 13 [3,1,0,7,12,5,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339521 : Forces 13 101 13 [3,1,0,7,0,5,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243639 : Forces 13 101 12 [3,1,0,7,0,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step339518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339519⟩, True.intro⟩, step339520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243640 : Forces 13 101 12 [3,1,0,7,0,5,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159593 : Forces 13 101 11 [3,1,0,7,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step243636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243637⟩, True.intro⟩, step243638⟩, True.intro⟩, step243639⟩, True.intro⟩, True.intro⟩, step243640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243641 : Forces 13 101 12 [3,1,0,7,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243642 : Forces 13 101 12 [3,1,11,7,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step243643 : Forces 13 101 12 [3,1,0,7,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243644 : Forces 13 101 12 [3,1,0,7,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step339522 : Forces 13 101 13 [3,1,0,7,0,5,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339523 : Forces 13 101 13 [3,1,12,7,0,5,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step398714 : Forces 13 101 14 [3,1,0,7,12,5,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398715 : Forces 13 101 14 [3,1,13,7,12,5,0,9,11,10,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step398716 : Forces 13 101 14 [3,1,0,7,12,5,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step339524 : Forces 13 101 13 [3,1,0,7,12,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step398714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339525 : Forces 13 101 13 [3,1,0,7,0,5,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step243645 : Forces 13 101 12 [3,1,0,7,0,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step339522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339523⟩, True.intro⟩, step339524⟩, True.intro⟩, step339525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159594 : Forces 13 101 11 [3,1,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step243641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243642⟩, True.intro⟩, step243643⟩, True.intro⟩, step243644⟩, True.intro⟩, step243645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95212 : Forces 13 101 10 [3,1,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step159589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159590⟩, True.intro⟩, step159591⟩, True.intro⟩, step159592⟩, True.intro⟩, step159593⟩, step159594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159595 : Forces 13 101 11 [3,1,0,7,0,5,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159596 : Forces 13 101 11 [3,1,10,7,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step243646 : Forces 13 101 12 [3,1,0,7,10,5,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243647 : Forces 13 101 12 [3,1,11,7,10,5,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339526 : Forces 13 101 13 [3,1,0,7,10,5,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339527 : Forces 13 101 13 [3,1,12,7,10,5,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step398717 : Forces 13 101 14 [3,1,0,7,10,5,11,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398718 : Forces 13 101 14 [3,1,13,7,10,5,11,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398719 : Forces 13 101 14 [3,1,0,7,10,5,11,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339528 : Forces 13 101 13 [3,1,0,7,10,5,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step398717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398720 : Forces 13 101 14 [3,1,0,7,10,5,11,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398721 : Forces 13 101 14 [3,1,13,7,10,5,11,0,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step398722 : Forces 13 101 14 [3,1,0,7,10,5,11,13,9,12,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step339529 : Forces 13 101 13 [3,1,0,7,10,5,11,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step398720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243648 : Forces 13 101 12 [3,1,0,7,10,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step339526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339528⟩, True.intro⟩, step339529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339530 : Forces 13 101 13 [3,1,0,7,10,5,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339531 : Forces 13 101 13 [3,1,12,7,10,5,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step339532 : Forces 13 101 13 [3,1,0,7,10,5,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step339533 : Forces 13 101 13 [3,1,0,7,10,5,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243649 : Forces 13 101 12 [3,1,0,7,10,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step339530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339532⟩, True.intro⟩, True.intro⟩, step339533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243650 : Forces 13 101 12 [3,1,0,7,10,5,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159597 : Forces 13 101 11 [3,1,0,7,10,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243648⟩, step243649⟩, True.intro⟩, step243650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243651 : Forces 13 101 12 [3,1,0,7,0,5,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243652 : Forces 13 101 12 [3,1,11,7,0,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339534 : Forces 13 101 13 [3,1,0,7,11,5,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339535 : Forces 13 101 13 [3,1,12,7,11,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398723 : Forces 13 101 14 [3,1,0,7,11,5,10,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398724 : Forces 13 101 14 [3,1,13,7,11,5,10,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398725 : Forces 13 101 14 [3,1,0,7,11,5,10,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339536 : Forces 13 101 13 [3,1,0,7,11,5,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step398723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339537 : Forces 13 101 13 [3,1,0,7,11,5,10,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243653 : Forces 13 101 12 [3,1,0,7,11,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step339534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339536⟩, True.intro⟩, step339537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339538 : Forces 13 101 13 [3,1,0,7,0,5,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339539 : Forces 13 101 13 [3,1,12,7,0,5,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step398726 : Forces 13 101 14 [3,1,0,7,12,5,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398727 : Forces 13 101 14 [3,1,13,7,12,5,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step398728 : Forces 13 101 14 [3,1,0,7,12,5,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339540 : Forces 13 101 13 [3,1,0,7,12,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339541 : Forces 13 101 13 [3,1,0,7,0,5,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243654 : Forces 13 101 12 [3,1,0,7,0,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step339538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339539⟩, True.intro⟩, step339540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339542 : Forces 13 101 13 [3,1,0,7,0,5,10,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339543 : Forces 13 101 13 [3,1,12,7,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339544 : Forces 13 101 13 [3,1,0,7,12,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step398729 : Forces 13 101 14 [3,1,0,7,0,5,10,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398730 : Forces 13 101 14 [3,1,13,7,0,5,10,12,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398731 : Forces 13 101 14 [3,1,0,7,13,5,10,12,9,11,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step339545 : Forces 13 101 13 [3,1,0,7,0,5,10,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step398729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398730⟩, True.intro⟩, step398731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243655 : Forces 13 101 12 [3,1,0,7,0,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step339542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339543⟩, True.intro⟩, step339544⟩, True.intro⟩, True.intro⟩, step339545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159598 : Forces 13 101 11 [3,1,0,7,0,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243652⟩, True.intro⟩, step243653⟩, True.intro⟩, True.intro⟩, step243654⟩, True.intro⟩, step243655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243656 : Forces 13 101 12 [3,1,0,7,0,5,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243657 : Forces 13 101 12 [3,1,11,7,0,5,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step339546 : Forces 13 101 13 [3,1,0,7,11,5,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339547 : Forces 13 101 13 [3,1,12,7,11,5,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step398732 : Forces 13 101 14 [3,1,0,7,11,5,12,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398733 : Forces 13 101 14 [3,1,13,7,11,5,12,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step398734 : Forces 13 101 14 [3,1,0,7,11,5,12,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339548 : Forces 13 101 13 [3,1,0,7,11,5,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339549 : Forces 13 101 13 [3,1,0,7,11,5,0,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step243658 : Forces 13 101 12 [3,1,0,7,11,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step339546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339548⟩, True.intro⟩, True.intro⟩, step339549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339550 : Forces 13 101 13 [3,1,0,7,0,5,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339551 : Forces 13 101 13 [3,1,12,7,0,5,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step339552 : Forces 13 101 13 [3,1,0,7,12,5,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339553 : Forces 13 101 13 [3,1,0,7,0,5,11,10,9,12,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step243659 : Forces 13 101 12 [3,1,0,7,0,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step339550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339551⟩, True.intro⟩, step339552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243660 : Forces 13 101 12 [3,1,0,7,0,5,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159599 : Forces 13 101 11 [3,1,0,7,0,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step243656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243657⟩, True.intro⟩, step243658⟩, True.intro⟩, step243659⟩, True.intro⟩, True.intro⟩, step243660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243661 : Forces 13 101 12 [3,1,0,7,0,5,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243662 : Forces 13 101 12 [3,1,11,7,0,5,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step243663 : Forces 13 101 12 [3,1,0,7,11,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243664 : Forces 13 101 12 [3,1,0,7,0,5,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step339554 : Forces 13 101 13 [3,1,0,7,0,5,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339555 : Forces 13 101 13 [3,1,12,7,0,5,0,11,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step339556 : Forces 13 101 13 [3,1,0,7,12,5,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step398735 : Forces 13 101 14 [3,1,0,7,0,5,12,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398736 : Forces 13 101 14 [3,1,13,7,0,5,12,11,9,10,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step398737 : Forces 13 101 14 [3,1,0,7,13,5,12,11,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step339557 : Forces 13 101 13 [3,1,0,7,0,5,12,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step398735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398736⟩, True.intro⟩, step398737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243665 : Forces 13 101 12 [3,1,0,7,0,5,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step339554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339555⟩, True.intro⟩, step339556⟩, True.intro⟩, step339557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159600 : Forces 13 101 11 [3,1,0,7,0,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step243661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243662⟩, True.intro⟩, step243663⟩, True.intro⟩, step243664⟩, step243665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95213 : Forces 13 101 10 [3,1,0,7,0,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step159595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159596⟩, True.intro⟩, step159597⟩, True.intro⟩, step159598⟩, step159599⟩, True.intro⟩, step159600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159601 : Forces 13 101 11 [3,1,0,7,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159602 : Forces 13 101 11 [3,1,10,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step159603 : Forces 13 101 11 [3,1,0,7,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step159604 : Forces 13 101 11 [3,1,0,7,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step243666 : Forces 13 101 12 [3,1,0,7,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243667 : Forces 13 101 12 [3,1,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339558 : Forces 13 101 13 [3,1,0,7,11,5,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339559 : Forces 13 101 13 [3,1,12,7,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339560 : Forces 13 101 13 [3,1,0,7,11,5,12,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step398738 : Forces 13 101 14 [3,1,0,7,11,5,0,10,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398739 : Forces 13 101 14 [3,1,13,7,11,5,0,10,12,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398740 : Forces 13 101 14 [3,1,0,7,11,5,13,10,12,9,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step339561 : Forces 13 101 13 [3,1,0,7,11,5,0,10,12,9,6,2] [] Required := by
  refine splitGap ?_ step398738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243668 : Forces 13 101 12 [3,1,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step339558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339560⟩, True.intro⟩, step339561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339562 : Forces 13 101 13 [3,1,0,7,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339563 : Forces 13 101 13 [3,1,12,7,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339564 : Forces 13 101 13 [3,1,0,7,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339565 : Forces 13 101 13 [3,1,0,7,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step243669 : Forces 13 101 12 [3,1,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step339562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339563⟩, True.intro⟩, step339564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339566 : Forces 13 101 13 [3,1,0,7,0,5,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339567 : Forces 13 101 13 [3,1,12,7,0,5,0,10,11,9,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step339568 : Forces 13 101 13 [3,1,0,7,12,5,0,10,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339569 : Forces 13 101 13 [3,1,0,7,0,5,12,10,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243670 : Forces 13 101 12 [3,1,0,7,0,5,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step339566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339567⟩, True.intro⟩, step339568⟩, True.intro⟩, step339569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159605 : Forces 13 101 11 [3,1,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step243666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243667⟩, True.intro⟩, step243668⟩, True.intro⟩, step243669⟩, True.intro⟩, step243670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243671 : Forces 13 101 12 [3,1,0,7,0,5,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243672 : Forces 13 101 12 [3,1,11,7,0,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339570 : Forces 13 101 13 [3,1,0,7,11,5,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step339571 : Forces 13 101 13 [3,1,12,7,11,5,0,0,10,9,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step339572 : Forces 13 101 13 [3,1,0,7,11,5,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step398741 : Forces 13 101 14 [3,1,0,7,11,5,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398742 : Forces 13 101 14 [3,1,13,7,11,5,0,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398743 : Forces 13 101 14 [3,1,0,7,11,5,13,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step339573 : Forces 13 101 13 [3,1,0,7,11,5,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step398741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243673 : Forces 13 101 12 [3,1,0,7,11,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step339570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339572⟩, step339573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339574 : Forces 13 101 13 [3,1,0,7,0,5,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339575 : Forces 13 101 13 [3,1,12,7,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step339576 : Forces 13 101 13 [3,1,0,7,12,5,11,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398744 : Forces 13 101 14 [3,1,0,7,0,5,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398745 : Forces 13 101 14 [3,1,13,7,0,5,11,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398746 : Forces 13 101 14 [3,1,0,7,13,5,11,12,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step339577 : Forces 13 101 13 [3,1,0,7,0,5,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step398744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398745⟩, True.intro⟩, step398746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243674 : Forces 13 101 12 [3,1,0,7,0,5,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step339574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339575⟩, True.intro⟩, step339576⟩, True.intro⟩, True.intro⟩, step339577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339578 : Forces 13 101 13 [3,1,0,7,0,5,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339579 : Forces 13 101 13 [3,1,12,7,0,5,0,11,10,9,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step339580 : Forces 13 101 13 [3,1,0,7,12,5,0,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339581 : Forces 13 101 13 [3,1,0,7,0,5,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243675 : Forces 13 101 12 [3,1,0,7,0,5,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step339578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339579⟩, True.intro⟩, step339580⟩, True.intro⟩, step339581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159606 : Forces 13 101 11 [3,1,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step243671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243672⟩, True.intro⟩, step243673⟩, True.intro⟩, step243674⟩, step243675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95214 : Forces 13 101 10 [3,1,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step159601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159602⟩, True.intro⟩, step159603⟩, True.intro⟩, step159604⟩, step159605⟩, step159606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46417 : Forces 13 101 9 [3,1,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95209⟩, True.intro⟩, step95210⟩, True.intro⟩, step95211⟩, step95212⟩, step95213⟩, step95214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20341 : Forces 13 101 8 [3,1,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46417
  decide +kernel

end Pure13L101
