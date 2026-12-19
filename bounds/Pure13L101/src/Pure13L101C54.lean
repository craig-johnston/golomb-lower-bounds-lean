import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22781 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22782 : Forces 13 101 9 [1,2,8,6,0,0,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step101438 : Forces 13 101 11 [1,2,0,6,8,0,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101439 : Forces 13 101 11 [1,2,10,6,8,0,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step166593 : Forces 13 101 12 [1,2,0,6,8,10,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166594 : Forces 13 101 12 [1,2,11,6,8,10,7,0,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166595 : Forces 13 101 12 [1,2,0,6,8,10,7,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step253676 : Forces 13 101 13 [1,2,0,6,8,10,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253677 : Forces 13 101 13 [1,2,12,6,8,10,7,0,11,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step349450 : Forces 13 101 14 [1,2,0,6,8,10,7,12,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349451 : Forces 13 101 14 [1,2,13,6,8,10,7,12,11,0,4,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step349452 : Forces 13 101 14 [1,2,0,6,8,10,7,12,11,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step253678 : Forces 13 101 13 [1,2,0,6,8,10,7,12,11,0,4,5] [] Required := by
  refine splitGap ?_ step349450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349453 : Forces 13 101 14 [1,2,0,6,8,10,7,0,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349454 : Forces 13 101 14 [1,2,13,6,8,10,7,0,11,12,4,5] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step349455 : Forces 13 101 14 [1,2,0,6,8,10,7,13,11,12,4,5] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step253679 : Forces 13 101 13 [1,2,0,6,8,10,7,0,11,12,4,5] [] Required := by
  refine splitGap ?_ step349453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166596 : Forces 13 101 12 [1,2,0,6,8,10,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253678⟩, True.intro⟩, step253679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253680 : Forces 13 101 13 [1,2,0,6,8,10,7,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step253681 : Forces 13 101 13 [1,2,12,6,8,10,7,0,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step349456 : Forces 13 101 14 [1,2,0,6,8,10,7,12,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349457 : Forces 13 101 14 [1,2,13,6,8,10,7,12,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349458 : Forces 13 101 14 [1,2,0,6,8,10,7,12,13,11,4,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step253682 : Forces 13 101 13 [1,2,0,6,8,10,7,12,0,11,4,5] [] Required := by
  refine splitGap ?_ step349456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349459 : Forces 13 101 14 [1,2,0,6,8,10,7,0,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349460 : Forces 13 101 14 [1,2,13,6,8,10,7,0,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349461 : Forces 13 101 14 [1,2,0,6,8,10,7,13,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253683 : Forces 13 101 13 [1,2,0,6,8,10,7,0,12,11,4,5] [] Required := by
  refine splitGap ?_ step349459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166597 : Forces 13 101 12 [1,2,0,6,8,10,7,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step253680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253682⟩, step253683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101440 : Forces 13 101 11 [1,2,0,6,8,10,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166595⟩, step166596⟩, step166597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166598 : Forces 13 101 12 [1,2,0,6,8,0,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166599 : Forces 13 101 12 [1,2,11,6,8,0,7,10,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step253684 : Forces 13 101 13 [1,2,0,6,8,11,7,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253685 : Forces 13 101 13 [1,2,12,6,8,11,7,10,0,0,4,5] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step349462 : Forces 13 101 14 [1,2,0,6,8,11,7,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349463 : Forces 13 101 14 [1,2,13,6,8,11,7,10,12,0,4,5] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step349464 : Forces 13 101 14 [1,2,0,6,8,11,7,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step253686 : Forces 13 101 13 [1,2,0,6,8,11,7,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step349462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349465 : Forces 13 101 14 [1,2,0,6,8,11,7,10,0,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349466 : Forces 13 101 14 [1,2,13,6,8,11,7,10,0,12,4,5] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step349467 : Forces 13 101 14 [1,2,0,6,8,11,7,10,13,12,4,5] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step253687 : Forces 13 101 13 [1,2,0,6,8,11,7,10,0,12,4,5] [] Required := by
  refine splitGap ?_ step349465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166600 : Forces 13 101 12 [1,2,0,6,8,11,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step253684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253686⟩, step253687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253688 : Forces 13 101 13 [1,2,0,6,8,0,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253689 : Forces 13 101 13 [1,2,12,6,8,0,7,10,11,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step349468 : Forces 13 101 14 [1,2,0,6,8,12,7,10,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349469 : Forces 13 101 14 [1,2,13,6,8,12,7,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step349470 : Forces 13 101 14 [1,2,0,6,8,12,7,10,11,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step253690 : Forces 13 101 13 [1,2,0,6,8,12,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step349468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253691 : Forces 13 101 13 [1,2,0,6,8,0,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166601 : Forces 13 101 12 [1,2,0,6,8,0,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step253688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253689⟩, True.intro⟩, True.intro⟩, step253690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253692 : Forces 13 101 13 [1,2,0,6,8,0,7,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253693 : Forces 13 101 13 [1,2,12,6,8,0,7,10,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253694 : Forces 13 101 13 [1,2,0,6,8,12,7,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349471 : Forces 13 101 14 [1,2,0,6,8,0,7,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349472 : Forces 13 101 14 [1,2,13,6,8,0,7,10,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349473 : Forces 13 101 14 [1,2,0,6,8,13,7,10,12,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step253695 : Forces 13 101 13 [1,2,0,6,8,0,7,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step349471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349472⟩, True.intro⟩, True.intro⟩, step349473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166602 : Forces 13 101 12 [1,2,0,6,8,0,7,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step253692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253693⟩, True.intro⟩, True.intro⟩, step253694⟩, True.intro⟩, True.intro⟩, step253695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101441 : Forces 13 101 11 [1,2,0,6,8,0,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166599⟩, True.intro⟩, True.intro⟩, step166600⟩, True.intro⟩, True.intro⟩, step166601⟩, step166602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166603 : Forces 13 101 12 [1,2,0,6,8,0,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166604 : Forces 13 101 12 [1,2,11,6,8,0,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253696 : Forces 13 101 13 [1,2,0,6,8,11,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253697 : Forces 13 101 13 [1,2,12,6,8,11,7,0,10,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253698 : Forces 13 101 13 [1,2,0,6,8,11,7,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step253699 : Forces 13 101 13 [1,2,0,6,8,11,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step166605 : Forces 13 101 12 [1,2,0,6,8,11,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253698⟩, True.intro⟩, step253699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253700 : Forces 13 101 13 [1,2,0,6,8,0,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253701 : Forces 13 101 13 [1,2,12,6,8,0,7,11,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step349474 : Forces 13 101 14 [1,2,0,6,8,12,7,11,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349475 : Forces 13 101 14 [1,2,13,6,8,12,7,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step349476 : Forces 13 101 14 [1,2,0,6,8,12,7,11,10,13,4,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step253702 : Forces 13 101 13 [1,2,0,6,8,12,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step349474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253703 : Forces 13 101 13 [1,2,0,6,8,0,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166606 : Forces 13 101 12 [1,2,0,6,8,0,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step253700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253701⟩, True.intro⟩, True.intro⟩, step253702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253704 : Forces 13 101 13 [1,2,0,6,8,0,7,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253705 : Forces 13 101 13 [1,2,12,6,8,0,7,0,10,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253706 : Forces 13 101 13 [1,2,0,6,8,12,7,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349477 : Forces 13 101 14 [1,2,0,6,8,0,7,12,10,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349478 : Forces 13 101 14 [1,2,13,6,8,0,7,12,10,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349479 : Forces 13 101 14 [1,2,0,6,8,13,7,12,10,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step253707 : Forces 13 101 13 [1,2,0,6,8,0,7,12,10,11,4,5] [] Required := by
  refine splitGap ?_ step349477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349478⟩, True.intro⟩, True.intro⟩, step349479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166607 : Forces 13 101 12 [1,2,0,6,8,0,7,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step253704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253705⟩, True.intro⟩, True.intro⟩, step253706⟩, True.intro⟩, step253707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101442 : Forces 13 101 11 [1,2,0,6,8,0,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166604⟩, True.intro⟩, True.intro⟩, step166605⟩, True.intro⟩, step166606⟩, True.intro⟩, step166607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101443 : Forces 13 101 11 [1,2,0,6,8,0,7,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51238 : Forces 13 101 10 [1,2,0,6,8,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101439⟩, True.intro⟩, True.intro⟩, step101440⟩, True.intro⟩, step101441⟩, step101442⟩, step101443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22783 : Forces 13 101 9 [1,2,0,6,8,0,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51238
  decide +kernel

theorem step101444 : Forces 13 101 11 [1,2,0,6,0,8,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101445 : Forces 13 101 11 [1,2,10,6,0,8,7,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c8420314a),(1,p 0x264210)] ?_
  decide +kernel

theorem step166608 : Forces 13 101 12 [1,2,0,6,10,8,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166609 : Forces 13 101 12 [1,2,11,6,10,8,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step166610 : Forces 13 101 12 [1,2,0,6,10,8,7,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step253708 : Forces 13 101 13 [1,2,0,6,10,8,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253709 : Forces 13 101 13 [1,2,12,6,10,8,7,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step349480 : Forces 13 101 14 [1,2,0,6,10,8,7,12,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349481 : Forces 13 101 14 [1,2,13,6,10,8,7,12,11,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step349482 : Forces 13 101 14 [1,2,0,6,10,8,7,12,11,13,4,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step253710 : Forces 13 101 13 [1,2,0,6,10,8,7,12,11,0,4,5] [] Required := by
  refine splitGap ?_ step349480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253711 : Forces 13 101 13 [1,2,0,6,10,8,7,0,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166611 : Forces 13 101 12 [1,2,0,6,10,8,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253710⟩, True.intro⟩, step253711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166612 : Forces 13 101 12 [1,2,0,6,10,8,7,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101446 : Forces 13 101 11 [1,2,0,6,10,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166610⟩, step166611⟩, step166612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166613 : Forces 13 101 12 [1,2,0,6,0,8,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166614 : Forces 13 101 12 [1,2,11,6,0,8,7,10,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step166615 : Forces 13 101 12 [1,2,0,6,11,8,7,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step253712 : Forces 13 101 13 [1,2,0,6,0,8,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253713 : Forces 13 101 13 [1,2,12,6,0,8,7,10,11,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step349483 : Forces 13 101 14 [1,2,0,6,12,8,7,10,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349484 : Forces 13 101 14 [1,2,13,6,12,8,7,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step349485 : Forces 13 101 14 [1,2,0,6,12,8,7,10,11,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step253714 : Forces 13 101 13 [1,2,0,6,12,8,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step349483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253715 : Forces 13 101 13 [1,2,0,6,0,8,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166616 : Forces 13 101 12 [1,2,0,6,0,8,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step253712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253713⟩, True.intro⟩, step253714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166617 : Forces 13 101 12 [1,2,0,6,0,8,7,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101447 : Forces 13 101 11 [1,2,0,6,0,8,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166614⟩, True.intro⟩, step166615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166616⟩, step166617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166618 : Forces 13 101 12 [1,2,0,6,0,8,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166619 : Forces 13 101 12 [1,2,11,6,0,8,7,0,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step253716 : Forces 13 101 13 [1,2,0,6,11,8,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253717 : Forces 13 101 13 [1,2,12,6,11,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253718 : Forces 13 101 13 [1,2,0,6,11,8,7,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step253719 : Forces 13 101 13 [1,2,0,6,11,8,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step166620 : Forces 13 101 12 [1,2,0,6,11,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253718⟩, True.intro⟩, step253719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253720 : Forces 13 101 13 [1,2,0,6,0,8,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253721 : Forces 13 101 13 [1,2,12,6,0,8,7,11,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step253722 : Forces 13 101 13 [1,2,0,6,12,8,7,11,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253723 : Forces 13 101 13 [1,2,0,6,0,8,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166621 : Forces 13 101 12 [1,2,0,6,0,8,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step253720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253721⟩, True.intro⟩, step253722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166622 : Forces 13 101 12 [1,2,0,6,0,8,7,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101448 : Forces 13 101 11 [1,2,0,6,0,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166619⟩, True.intro⟩, step166620⟩, True.intro⟩, True.intro⟩, step166621⟩, True.intro⟩, step166622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166623 : Forces 13 101 12 [1,2,0,6,0,8,7,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step166624 : Forces 13 101 12 [1,2,11,6,0,8,7,0,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step166625 : Forces 13 101 12 [1,2,0,6,11,8,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253724 : Forces 13 101 13 [1,2,0,6,0,8,7,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253725 : Forces 13 101 13 [1,2,12,6,0,8,7,11,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253726 : Forces 13 101 13 [1,2,0,6,12,8,7,11,0,10,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253727 : Forces 13 101 13 [1,2,0,6,0,8,7,11,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166626 : Forces 13 101 12 [1,2,0,6,0,8,7,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step253724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253725⟩, True.intro⟩, step253726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253728 : Forces 13 101 13 [1,2,0,6,0,8,7,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step253729 : Forces 13 101 13 [1,2,12,6,0,8,7,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step349486 : Forces 13 101 14 [1,2,0,6,12,8,7,0,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349487 : Forces 13 101 14 [1,2,13,6,12,8,7,0,11,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349488 : Forces 13 101 14 [1,2,0,6,12,8,7,13,11,10,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step253730 : Forces 13 101 13 [1,2,0,6,12,8,7,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step349486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253731 : Forces 13 101 13 [1,2,0,6,0,8,7,12,11,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166627 : Forces 13 101 12 [1,2,0,6,0,8,7,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step253728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253729⟩, True.intro⟩, step253730⟩, True.intro⟩, True.intro⟩, step253731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101449 : Forces 13 101 11 [1,2,0,6,0,8,7,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step166623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166624⟩, True.intro⟩, step166625⟩, True.intro⟩, True.intro⟩, step166626⟩, step166627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51239 : Forces 13 101 10 [1,2,0,6,0,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101445⟩, True.intro⟩, step101446⟩, True.intro⟩, True.intro⟩, step101447⟩, step101448⟩, step101449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22784 : Forces 13 101 9 [1,2,0,6,0,8,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51239
  decide +kernel

theorem step101450 : Forces 13 101 11 [1,2,0,6,0,0,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101451 : Forces 13 101 11 [1,2,10,6,0,0,7,8,0,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step166628 : Forces 13 101 12 [1,2,0,6,10,0,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166629 : Forces 13 101 12 [1,2,11,6,10,0,7,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step253732 : Forces 13 101 13 [1,2,0,6,10,11,7,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253733 : Forces 13 101 13 [1,2,12,6,10,11,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step253734 : Forces 13 101 13 [1,2,0,6,10,11,7,8,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step253735 : Forces 13 101 13 [1,2,0,6,10,11,7,8,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166630 : Forces 13 101 12 [1,2,0,6,10,11,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step253732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253734⟩, step253735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253736 : Forces 13 101 13 [1,2,0,6,10,0,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253737 : Forces 13 101 13 [1,2,12,6,10,0,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step253738 : Forces 13 101 13 [1,2,0,6,10,12,7,8,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253739 : Forces 13 101 13 [1,2,0,6,10,0,7,8,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166631 : Forces 13 101 12 [1,2,0,6,10,0,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step253736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253737⟩, True.intro⟩, True.intro⟩, step253738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166632 : Forces 13 101 12 [1,2,0,6,10,0,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101452 : Forces 13 101 11 [1,2,0,6,10,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166629⟩, True.intro⟩, True.intro⟩, step166630⟩, True.intro⟩, True.intro⟩, step166631⟩, step166632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166633 : Forces 13 101 12 [1,2,0,6,0,10,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166634 : Forces 13 101 12 [1,2,11,6,0,10,7,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166635 : Forces 13 101 12 [1,2,0,6,11,10,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253740 : Forces 13 101 13 [1,2,0,6,0,10,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253741 : Forces 13 101 13 [1,2,12,6,0,10,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step349489 : Forces 13 101 14 [1,2,0,6,12,10,7,8,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349490 : Forces 13 101 14 [1,2,13,6,12,10,7,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step349491 : Forces 13 101 14 [1,2,0,6,12,10,7,8,11,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step253742 : Forces 13 101 13 [1,2,0,6,12,10,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step349489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349492 : Forces 13 101 14 [1,2,0,6,0,10,7,8,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349493 : Forces 13 101 14 [1,2,13,6,0,10,7,8,11,12,4,5] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step349494 : Forces 13 101 14 [1,2,0,6,13,10,7,8,11,12,4,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step253743 : Forces 13 101 13 [1,2,0,6,0,10,7,8,11,12,4,5] [] Required := by
  refine splitGap ?_ step349492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349493⟩, True.intro⟩, step349494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166636 : Forces 13 101 12 [1,2,0,6,0,10,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step253740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253741⟩, True.intro⟩, step253742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166637 : Forces 13 101 12 [1,2,0,6,0,10,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101453 : Forces 13 101 11 [1,2,0,6,0,10,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166634⟩, True.intro⟩, step166635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166636⟩, step166637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166638 : Forces 13 101 12 [1,2,0,6,0,0,7,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166639 : Forces 13 101 12 [1,2,11,6,0,0,7,8,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step253744 : Forces 13 101 13 [1,2,0,6,11,0,7,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253745 : Forces 13 101 13 [1,2,12,6,11,0,7,8,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step349495 : Forces 13 101 14 [1,2,0,6,11,12,7,8,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349496 : Forces 13 101 14 [1,2,13,6,11,12,7,8,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step349497 : Forces 13 101 14 [1,2,0,6,11,12,7,8,10,13,4,5] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step253746 : Forces 13 101 13 [1,2,0,6,11,12,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step349495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253747 : Forces 13 101 13 [1,2,0,6,11,0,7,8,10,12,4,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step166640 : Forces 13 101 12 [1,2,0,6,11,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step253744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253745⟩, True.intro⟩, True.intro⟩, step253746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166641 : Forces 13 101 12 [1,2,0,6,0,11,7,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166642 : Forces 13 101 12 [1,2,0,6,0,0,7,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101454 : Forces 13 101 11 [1,2,0,6,0,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step166638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166639⟩, True.intro⟩, step166640⟩, step166641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166643 : Forces 13 101 12 [1,2,0,6,0,0,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166644 : Forces 13 101 12 [1,2,11,6,0,0,7,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253748 : Forces 13 101 13 [1,2,0,6,11,0,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253749 : Forces 13 101 13 [1,2,12,6,11,0,7,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253750 : Forces 13 101 13 [1,2,0,6,11,12,7,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step253751 : Forces 13 101 13 [1,2,0,6,11,0,7,8,12,10,4,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step166645 : Forces 13 101 12 [1,2,0,6,11,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step253748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253749⟩, True.intro⟩, True.intro⟩, step253750⟩, True.intro⟩, True.intro⟩, step253751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253752 : Forces 13 101 13 [1,2,0,6,0,11,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253753 : Forces 13 101 13 [1,2,12,6,0,11,7,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253754 : Forces 13 101 13 [1,2,0,6,12,11,7,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step253755 : Forces 13 101 13 [1,2,0,6,0,11,7,8,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166646 : Forces 13 101 12 [1,2,0,6,0,11,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step253752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253753⟩, True.intro⟩, step253754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166647 : Forces 13 101 12 [1,2,0,6,0,0,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101455 : Forces 13 101 11 [1,2,0,6,0,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step166643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166644⟩, True.intro⟩, step166645⟩, step166646⟩, True.intro⟩, True.intro⟩, step166647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51240 : Forces 13 101 10 [1,2,0,6,0,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101451⟩, True.intro⟩, step101452⟩, step101453⟩, True.intro⟩, True.intro⟩, step101454⟩, step101455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22785 : Forces 13 101 9 [1,2,0,6,0,0,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51240
  decide +kernel

theorem step101456 : Forces 13 101 11 [1,2,0,6,0,0,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101457 : Forces 13 101 11 [1,2,10,6,0,0,7,0,8,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step166648 : Forces 13 101 12 [1,2,0,6,10,0,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166649 : Forces 13 101 12 [1,2,11,6,10,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step253756 : Forces 13 101 13 [1,2,0,6,10,11,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253757 : Forces 13 101 13 [1,2,12,6,10,11,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253758 : Forces 13 101 13 [1,2,0,6,10,11,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step253759 : Forces 13 101 13 [1,2,0,6,10,11,7,0,8,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166650 : Forces 13 101 12 [1,2,0,6,10,11,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step253756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253758⟩, True.intro⟩, step253759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253760 : Forces 13 101 13 [1,2,0,6,10,0,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253761 : Forces 13 101 13 [1,2,12,6,10,0,7,11,8,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253762 : Forces 13 101 13 [1,2,0,6,10,12,7,11,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253763 : Forces 13 101 13 [1,2,0,6,10,0,7,11,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166651 : Forces 13 101 12 [1,2,0,6,10,0,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253761⟩, True.intro⟩, True.intro⟩, step253762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253764 : Forces 13 101 13 [1,2,0,6,10,0,7,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253765 : Forces 13 101 13 [1,2,12,6,10,0,7,0,8,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253766 : Forces 13 101 13 [1,2,0,6,10,12,7,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step253767 : Forces 13 101 13 [1,2,0,6,10,0,7,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166652 : Forces 13 101 12 [1,2,0,6,10,0,7,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step253764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253765⟩, True.intro⟩, True.intro⟩, step253766⟩, True.intro⟩, step253767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101458 : Forces 13 101 11 [1,2,0,6,10,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166649⟩, True.intro⟩, True.intro⟩, step166650⟩, True.intro⟩, step166651⟩, True.intro⟩, step166652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166653 : Forces 13 101 12 [1,2,0,6,0,10,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166654 : Forces 13 101 12 [1,2,11,6,0,10,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166655 : Forces 13 101 12 [1,2,0,6,11,10,7,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253768 : Forces 13 101 13 [1,2,0,6,0,10,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253769 : Forces 13 101 13 [1,2,12,6,0,10,7,11,8,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253770 : Forces 13 101 13 [1,2,0,6,12,10,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253771 : Forces 13 101 13 [1,2,0,6,0,10,7,11,8,12,4,5] [] Required := by
  refine priced 13 [(1,p 0x1e39482c418820c2),(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step166656 : Forces 13 101 12 [1,2,0,6,0,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253769⟩, True.intro⟩, step253770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253772 : Forces 13 101 13 [1,2,0,6,0,10,7,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step253773 : Forces 13 101 13 [1,2,12,6,0,10,7,0,8,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253774 : Forces 13 101 13 [1,2,0,6,12,10,7,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step253775 : Forces 13 101 13 [1,2,0,6,0,10,7,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166657 : Forces 13 101 12 [1,2,0,6,0,10,7,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step253772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253773⟩, True.intro⟩, step253774⟩, True.intro⟩, True.intro⟩, step253775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101459 : Forces 13 101 11 [1,2,0,6,0,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166654⟩, True.intro⟩, step166655⟩, True.intro⟩, True.intro⟩, step166656⟩, True.intro⟩, step166657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166658 : Forces 13 101 12 [1,2,0,6,0,0,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166659 : Forces 13 101 12 [1,2,11,6,0,0,7,10,8,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step166660 : Forces 13 101 12 [1,2,0,6,11,0,7,10,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166661 : Forces 13 101 12 [1,2,0,6,0,11,7,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166662 : Forces 13 101 12 [1,2,0,6,0,0,7,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101460 : Forces 13 101 11 [1,2,0,6,0,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step166658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166659⟩, True.intro⟩, step166660⟩, step166661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166663 : Forces 13 101 12 [1,2,0,6,0,0,7,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step166664 : Forces 13 101 12 [1,2,11,6,0,0,7,0,8,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253776 : Forces 13 101 13 [1,2,0,6,11,0,7,0,8,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253777 : Forces 13 101 13 [1,2,12,6,11,0,7,0,8,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253778 : Forces 13 101 13 [1,2,0,6,11,12,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step253779 : Forces 13 101 13 [1,2,0,6,11,0,7,12,8,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166665 : Forces 13 101 12 [1,2,0,6,11,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step253776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253777⟩, True.intro⟩, True.intro⟩, step253778⟩, True.intro⟩, step253779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166666 : Forces 13 101 12 [1,2,0,6,0,11,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step166667 : Forces 13 101 12 [1,2,0,6,0,0,7,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101461 : Forces 13 101 11 [1,2,0,6,0,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step166663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166664⟩, True.intro⟩, step166665⟩, step166666⟩, True.intro⟩, step166667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51241 : Forces 13 101 10 [1,2,0,6,0,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101457⟩, True.intro⟩, step101458⟩, step101459⟩, True.intro⟩, step101460⟩, True.intro⟩, step101461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22786 : Forces 13 101 9 [1,2,0,6,0,0,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51241
  decide +kernel

theorem step101462 : Forces 13 101 11 [1,2,0,6,0,0,7,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101463 : Forces 13 101 11 [1,2,10,6,0,0,7,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step166668 : Forces 13 101 12 [1,2,0,6,10,0,7,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166669 : Forces 13 101 12 [1,2,11,6,10,0,7,0,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step349498 : Forces 13 101 14 [1,2,0,6,10,11,7,0,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349499 : Forces 13 101 14 [1,2,13,6,10,11,7,0,0,8,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step404153 : Forces 13 101 15 [1,2,0,6,10,11,7,13,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404154 : Forces 13 101 15 [1,2,14,6,10,11,7,13,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404155 : Forces 13 101 15 [1,2,0,6,10,11,7,13,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349500 : Forces 13 101 14 [1,2,0,6,10,11,7,13,0,8,4,5] [] Required := by
  refine splitGap ?_ step404153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349501 : Forces 13 101 14 [1,2,0,6,10,11,7,0,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step253780 : Forces 13 101 13 [1,2,0,6,10,11,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step349498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349500⟩, step349501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166670 : Forces 13 101 12 [1,2,0,6,10,11,7,0,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253780
  decide +kernel

theorem step349502 : Forces 13 101 14 [1,2,0,6,10,0,7,11,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349503 : Forces 13 101 14 [1,2,13,6,10,0,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step404156 : Forces 13 101 15 [1,2,0,6,10,13,7,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404157 : Forces 13 101 15 [1,2,14,6,10,13,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404158 : Forces 13 101 15 [1,2,0,6,10,13,7,11,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349504 : Forces 13 101 14 [1,2,0,6,10,13,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step404156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404159 : Forces 13 101 15 [1,2,0,6,10,0,7,11,13,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404160 : Forces 13 101 15 [1,2,14,6,10,0,7,11,13,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404161 : Forces 13 101 15 [1,2,0,6,10,14,7,11,13,8,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step349505 : Forces 13 101 14 [1,2,0,6,10,0,7,11,13,8,4,5] [] Required := by
  refine splitGap ?_ step404159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404160⟩, True.intro⟩, True.intro⟩, step404161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253781 : Forces 13 101 13 [1,2,0,6,10,0,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step349502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349503⟩, True.intro⟩, True.intro⟩, step349504⟩, True.intro⟩, True.intro⟩, step349505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166671 : Forces 13 101 12 [1,2,0,6,10,0,7,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253781
  decide +kernel

theorem step349506 : Forces 13 101 14 [1,2,0,6,10,0,7,0,11,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step349507 : Forces 13 101 14 [1,2,13,6,10,0,7,0,11,8,4,5] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step349508 : Forces 13 101 14 [1,2,0,6,10,13,7,0,11,8,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step349509 : Forces 13 101 14 [1,2,0,6,10,0,7,13,11,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step253782 : Forces 13 101 13 [1,2,0,6,10,0,7,0,11,8,4,5] [] Required := by
  refine splitGap ?_ step349506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349507⟩, True.intro⟩, True.intro⟩, step349508⟩, True.intro⟩, step349509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166672 : Forces 13 101 12 [1,2,0,6,10,0,7,0,11,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253782
  decide +kernel

theorem step101464 : Forces 13 101 11 [1,2,0,6,10,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step166668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166669⟩, True.intro⟩, True.intro⟩, step166670⟩, True.intro⟩, step166671⟩, step166672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101465 : Forces 13 101 11 [1,2,0,6,0,10,7,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step101466 : Forces 13 101 11 [1,2,0,6,0,0,7,10,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step166673 : Forces 13 101 12 [1,2,0,6,0,0,7,0,10,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step166674 : Forces 13 101 12 [1,2,11,6,0,0,7,0,10,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step166675 : Forces 13 101 12 [1,2,0,6,11,0,7,0,10,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step166676 : Forces 13 101 12 [1,2,0,6,0,11,7,0,10,8,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step166677 : Forces 13 101 12 [1,2,0,6,0,0,7,11,10,8,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step101467 : Forces 13 101 11 [1,2,0,6,0,0,7,0,10,8,4,5] [] Required := by
  refine splitGap ?_ step166673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166674⟩, True.intro⟩, step166675⟩, step166676⟩, True.intro⟩, step166677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51242 : Forces 13 101 10 [1,2,0,6,0,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101463⟩, True.intro⟩, step101464⟩, step101465⟩, True.intro⟩, step101466⟩, step101467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22787 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51242
  decide +kernel

theorem step10625 : Forces 13 101 8 [1,2,0,6,0,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22782⟩, True.intro⟩, step22783⟩, step22784⟩, True.intro⟩, step22785⟩, step22786⟩, step22787⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
