import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22886 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22887 : Forces 13 101 9 [1,2,8,7,0,0,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step101822 : Forces 13 101 11 [1,2,0,7,8,0,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101823 : Forces 13 101 11 [1,2,10,7,8,0,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step167432 : Forces 13 101 12 [1,2,0,7,8,10,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167433 : Forces 13 101 12 [1,2,11,7,8,10,6,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step254643 : Forces 13 101 13 [1,2,0,7,8,10,6,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254644 : Forces 13 101 13 [1,2,12,7,8,10,6,11,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step349773 : Forces 13 101 14 [1,2,0,7,8,10,6,11,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349774 : Forces 13 101 14 [1,2,13,7,8,10,6,11,12,0,4,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step349775 : Forces 13 101 14 [1,2,0,7,8,10,6,11,12,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step254645 : Forces 13 101 13 [1,2,0,7,8,10,6,11,12,0,4,5] [] Required := by
  refine splitGap ?_ step349773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254646 : Forces 13 101 13 [1,2,0,7,8,10,6,11,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167434 : Forces 13 101 12 [1,2,0,7,8,10,6,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step254643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254645⟩, step254646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254647 : Forces 13 101 13 [1,2,0,7,8,10,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254648 : Forces 13 101 13 [1,2,12,7,8,10,6,0,11,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step254649 : Forces 13 101 13 [1,2,0,7,8,10,6,12,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254650 : Forces 13 101 13 [1,2,0,7,8,10,6,0,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167435 : Forces 13 101 12 [1,2,0,7,8,10,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254649⟩, True.intro⟩, step254650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167436 : Forces 13 101 12 [1,2,0,7,8,10,6,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101824 : Forces 13 101 11 [1,2,0,7,8,10,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167434⟩, step167435⟩, step167436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167437 : Forces 13 101 12 [1,2,0,7,8,0,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167438 : Forces 13 101 12 [1,2,11,7,8,0,6,10,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step254651 : Forces 13 101 13 [1,2,0,7,8,11,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254652 : Forces 13 101 13 [1,2,12,7,8,11,6,10,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step349776 : Forces 13 101 14 [1,2,0,7,8,11,6,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349777 : Forces 13 101 14 [1,2,13,7,8,11,6,10,12,0,4,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step349778 : Forces 13 101 14 [1,2,0,7,8,11,6,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254653 : Forces 13 101 13 [1,2,0,7,8,11,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step349776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254654 : Forces 13 101 13 [1,2,0,7,8,11,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167439 : Forces 13 101 12 [1,2,0,7,8,11,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254653⟩, step254654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254655 : Forces 13 101 13 [1,2,0,7,8,0,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254656 : Forces 13 101 13 [1,2,12,7,8,0,6,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254657 : Forces 13 101 13 [1,2,0,7,8,12,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254658 : Forces 13 101 13 [1,2,0,7,8,0,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167440 : Forces 13 101 12 [1,2,0,7,8,0,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254656⟩, True.intro⟩, True.intro⟩, step254657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167441 : Forces 13 101 12 [1,2,0,7,8,0,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101825 : Forces 13 101 11 [1,2,0,7,8,0,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167438⟩, True.intro⟩, True.intro⟩, step167439⟩, True.intro⟩, True.intro⟩, step167440⟩, step167441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167442 : Forces 13 101 12 [1,2,0,7,8,0,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167443 : Forces 13 101 12 [1,2,11,7,8,0,6,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step254659 : Forces 13 101 13 [1,2,0,7,8,11,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254660 : Forces 13 101 13 [1,2,12,7,8,11,6,0,10,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step349779 : Forces 13 101 14 [1,2,0,7,8,11,6,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349780 : Forces 13 101 14 [1,2,13,7,8,11,6,12,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step349781 : Forces 13 101 14 [1,2,0,7,8,11,6,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254661 : Forces 13 101 13 [1,2,0,7,8,11,6,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step349779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254662 : Forces 13 101 13 [1,2,0,7,8,11,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167444 : Forces 13 101 12 [1,2,0,7,8,11,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254661⟩, True.intro⟩, step254662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254663 : Forces 13 101 13 [1,2,0,7,8,0,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254664 : Forces 13 101 13 [1,2,12,7,8,0,6,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254665 : Forces 13 101 13 [1,2,0,7,8,12,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254666 : Forces 13 101 13 [1,2,0,7,8,0,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167445 : Forces 13 101 12 [1,2,0,7,8,0,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254664⟩, True.intro⟩, True.intro⟩, step254665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167446 : Forces 13 101 12 [1,2,0,7,8,0,6,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101826 : Forces 13 101 11 [1,2,0,7,8,0,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167443⟩, True.intro⟩, True.intro⟩, step167444⟩, True.intro⟩, step167445⟩, True.intro⟩, step167446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167447 : Forces 13 101 12 [1,2,0,7,8,0,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167448 : Forces 13 101 12 [1,2,11,7,8,0,6,0,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167449 : Forces 13 101 12 [1,2,0,7,8,11,6,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step254667 : Forces 13 101 13 [1,2,0,7,8,0,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254668 : Forces 13 101 13 [1,2,12,7,8,0,6,11,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349782 : Forces 13 101 14 [1,2,0,7,8,12,6,11,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349783 : Forces 13 101 14 [1,2,13,7,8,12,6,11,0,10,4,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step349784 : Forces 13 101 14 [1,2,0,7,8,12,6,11,13,10,4,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step254669 : Forces 13 101 13 [1,2,0,7,8,12,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step349782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349785 : Forces 13 101 14 [1,2,0,7,8,0,6,11,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349786 : Forces 13 101 14 [1,2,13,7,8,0,6,11,12,10,4,5] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step349787 : Forces 13 101 14 [1,2,0,7,8,13,6,11,12,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254670 : Forces 13 101 13 [1,2,0,7,8,0,6,11,12,10,4,5] [] Required := by
  refine splitGap ?_ step349785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349786⟩, True.intro⟩, True.intro⟩, step349787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167450 : Forces 13 101 12 [1,2,0,7,8,0,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step254667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254668⟩, True.intro⟩, True.intro⟩, step254669⟩, True.intro⟩, True.intro⟩, step254670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254671 : Forces 13 101 13 [1,2,0,7,8,0,6,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254672 : Forces 13 101 13 [1,2,12,7,8,0,6,0,11,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349788 : Forces 13 101 14 [1,2,0,7,8,12,6,0,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349789 : Forces 13 101 14 [1,2,13,7,8,12,6,0,11,10,4,5] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step349790 : Forces 13 101 14 [1,2,0,7,8,12,6,13,11,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step254673 : Forces 13 101 13 [1,2,0,7,8,12,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step349788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349791 : Forces 13 101 14 [1,2,0,7,8,0,6,12,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349792 : Forces 13 101 14 [1,2,13,7,8,0,6,12,11,10,4,5] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step349793 : Forces 13 101 14 [1,2,0,7,8,13,6,12,11,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254674 : Forces 13 101 13 [1,2,0,7,8,0,6,12,11,10,4,5] [] Required := by
  refine splitGap ?_ step349791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349792⟩, True.intro⟩, True.intro⟩, step349793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167451 : Forces 13 101 12 [1,2,0,7,8,0,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step254671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254672⟩, True.intro⟩, True.intro⟩, step254673⟩, True.intro⟩, step254674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101827 : Forces 13 101 11 [1,2,0,7,8,0,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step167447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167448⟩, True.intro⟩, True.intro⟩, step167449⟩, True.intro⟩, step167450⟩, step167451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51302 : Forces 13 101 10 [1,2,0,7,8,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101823⟩, True.intro⟩, True.intro⟩, step101824⟩, True.intro⟩, step101825⟩, step101826⟩, step101827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22888 : Forces 13 101 9 [1,2,0,7,8,0,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51302
  decide +kernel

theorem step101828 : Forces 13 101 11 [1,2,0,7,0,8,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101829 : Forces 13 101 11 [1,2,10,7,0,8,6,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c8420314a),(1,p 0x264210)] ?_
  decide +kernel

theorem step167452 : Forces 13 101 12 [1,2,0,7,10,8,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167453 : Forces 13 101 12 [1,2,11,7,10,8,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step167454 : Forces 13 101 12 [1,2,0,7,10,8,6,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step254675 : Forces 13 101 13 [1,2,0,7,10,8,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254676 : Forces 13 101 13 [1,2,12,7,10,8,6,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254677 : Forces 13 101 13 [1,2,0,7,10,8,6,12,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step349794 : Forces 13 101 14 [1,2,0,7,10,8,6,0,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349795 : Forces 13 101 14 [1,2,13,7,10,8,6,0,11,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349796 : Forces 13 101 14 [1,2,0,7,10,8,6,13,11,12,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step254678 : Forces 13 101 13 [1,2,0,7,10,8,6,0,11,12,4,5] [] Required := by
  refine splitGap ?_ step349794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167455 : Forces 13 101 12 [1,2,0,7,10,8,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254677⟩, True.intro⟩, step254678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254679 : Forces 13 101 13 [1,2,0,7,10,8,6,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step254680 : Forces 13 101 13 [1,2,12,7,10,8,6,0,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254681 : Forces 13 101 13 [1,2,0,7,10,8,6,12,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step349797 : Forces 13 101 14 [1,2,0,7,10,8,6,0,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349798 : Forces 13 101 14 [1,2,13,7,10,8,6,0,12,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349799 : Forces 13 101 14 [1,2,0,7,10,8,6,13,12,11,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step254682 : Forces 13 101 13 [1,2,0,7,10,8,6,0,12,11,4,5] [] Required := by
  refine splitGap ?_ step349797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167456 : Forces 13 101 12 [1,2,0,7,10,8,6,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step254679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254681⟩, step254682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101830 : Forces 13 101 11 [1,2,0,7,10,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167454⟩, step167455⟩, step167456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167457 : Forces 13 101 12 [1,2,0,7,0,8,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167458 : Forces 13 101 12 [1,2,11,7,0,8,6,10,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254683 : Forces 13 101 13 [1,2,0,7,11,8,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254684 : Forces 13 101 13 [1,2,12,7,11,8,6,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349800 : Forces 13 101 14 [1,2,0,7,11,8,6,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349801 : Forces 13 101 14 [1,2,13,7,11,8,6,10,12,0,4,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step349802 : Forces 13 101 14 [1,2,0,7,11,8,6,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254685 : Forces 13 101 13 [1,2,0,7,11,8,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step349800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254686 : Forces 13 101 13 [1,2,0,7,11,8,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167459 : Forces 13 101 12 [1,2,0,7,11,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254685⟩, step254686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254687 : Forces 13 101 13 [1,2,0,7,0,8,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254688 : Forces 13 101 13 [1,2,12,7,0,8,6,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254689 : Forces 13 101 13 [1,2,0,7,12,8,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254690 : Forces 13 101 13 [1,2,0,7,0,8,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167460 : Forces 13 101 12 [1,2,0,7,0,8,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254688⟩, True.intro⟩, step254689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254691 : Forces 13 101 13 [1,2,0,7,0,8,6,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254692 : Forces 13 101 13 [1,2,12,7,0,8,6,10,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254693 : Forces 13 101 13 [1,2,0,7,12,8,6,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349803 : Forces 13 101 14 [1,2,0,7,0,8,6,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349804 : Forces 13 101 14 [1,2,13,7,0,8,6,10,12,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349805 : Forces 13 101 14 [1,2,0,7,13,8,6,10,12,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254694 : Forces 13 101 13 [1,2,0,7,0,8,6,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step349803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349804⟩, True.intro⟩, step349805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167461 : Forces 13 101 12 [1,2,0,7,0,8,6,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step254691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254692⟩, True.intro⟩, step254693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101831 : Forces 13 101 11 [1,2,0,7,0,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167458⟩, True.intro⟩, step167459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167460⟩, step167461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167462 : Forces 13 101 12 [1,2,0,7,0,8,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167463 : Forces 13 101 12 [1,2,11,7,0,8,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254695 : Forces 13 101 13 [1,2,0,7,11,8,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254696 : Forces 13 101 13 [1,2,12,7,11,8,6,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254697 : Forces 13 101 13 [1,2,0,7,11,8,6,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254698 : Forces 13 101 13 [1,2,0,7,11,8,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167464 : Forces 13 101 12 [1,2,0,7,11,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254697⟩, True.intro⟩, step254698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254699 : Forces 13 101 13 [1,2,0,7,0,8,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254700 : Forces 13 101 13 [1,2,12,7,0,8,6,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254701 : Forces 13 101 13 [1,2,0,7,12,8,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254702 : Forces 13 101 13 [1,2,0,7,0,8,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167465 : Forces 13 101 12 [1,2,0,7,0,8,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254700⟩, True.intro⟩, step254701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254703 : Forces 13 101 13 [1,2,0,7,0,8,6,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254704 : Forces 13 101 13 [1,2,12,7,0,8,6,0,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254705 : Forces 13 101 13 [1,2,0,7,12,8,6,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349806 : Forces 13 101 14 [1,2,0,7,0,8,6,12,10,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349807 : Forces 13 101 14 [1,2,13,7,0,8,6,12,10,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349808 : Forces 13 101 14 [1,2,0,7,13,8,6,12,10,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254706 : Forces 13 101 13 [1,2,0,7,0,8,6,12,10,11,4,5] [] Required := by
  refine splitGap ?_ step349806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349807⟩, True.intro⟩, step349808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167466 : Forces 13 101 12 [1,2,0,7,0,8,6,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step254703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254704⟩, True.intro⟩, step254705⟩, True.intro⟩, True.intro⟩, step254706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101832 : Forces 13 101 11 [1,2,0,7,0,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167463⟩, True.intro⟩, step167464⟩, True.intro⟩, True.intro⟩, step167465⟩, True.intro⟩, step167466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101833 : Forces 13 101 11 [1,2,0,7,0,8,6,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51303 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101829⟩, True.intro⟩, step101830⟩, True.intro⟩, True.intro⟩, step101831⟩, step101832⟩, step101833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22889 : Forces 13 101 9 [1,2,0,7,0,8,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51303
  decide +kernel

theorem step101834 : Forces 13 101 11 [1,2,0,7,0,0,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101835 : Forces 13 101 11 [1,2,10,7,0,0,6,8,0,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step167467 : Forces 13 101 12 [1,2,0,7,10,0,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167468 : Forces 13 101 12 [1,2,11,7,10,0,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167469 : Forces 13 101 12 [1,2,0,7,10,11,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254707 : Forces 13 101 13 [1,2,0,7,10,0,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254708 : Forces 13 101 13 [1,2,12,7,10,0,6,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step349809 : Forces 13 101 14 [1,2,0,7,10,12,6,8,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349810 : Forces 13 101 14 [1,2,13,7,10,12,6,8,11,0,4,5] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step349811 : Forces 13 101 14 [1,2,0,7,10,12,6,8,11,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step254709 : Forces 13 101 13 [1,2,0,7,10,12,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step349809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254710 : Forces 13 101 13 [1,2,0,7,10,0,6,8,11,12,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167470 : Forces 13 101 12 [1,2,0,7,10,0,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254708⟩, True.intro⟩, True.intro⟩, step254709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254711 : Forces 13 101 13 [1,2,0,7,10,0,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254712 : Forces 13 101 13 [1,2,12,7,10,0,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349812 : Forces 13 101 14 [1,2,0,7,10,12,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349813 : Forces 13 101 14 [1,2,13,7,10,12,6,8,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349814 : Forces 13 101 14 [1,2,0,7,10,12,6,8,13,11,4,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step254713 : Forces 13 101 13 [1,2,0,7,10,12,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step349812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254714 : Forces 13 101 13 [1,2,0,7,10,0,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167471 : Forces 13 101 12 [1,2,0,7,10,0,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254712⟩, True.intro⟩, True.intro⟩, step254713⟩, True.intro⟩, True.intro⟩, step254714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101836 : Forces 13 101 11 [1,2,0,7,10,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167468⟩, True.intro⟩, True.intro⟩, step167469⟩, True.intro⟩, True.intro⟩, step167470⟩, step167471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167472 : Forces 13 101 12 [1,2,0,7,0,10,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167473 : Forces 13 101 12 [1,2,11,7,0,10,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step254715 : Forces 13 101 13 [1,2,0,7,11,10,6,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254716 : Forces 13 101 13 [1,2,12,7,11,10,6,8,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349815 : Forces 13 101 14 [1,2,0,7,11,10,6,8,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349816 : Forces 13 101 14 [1,2,13,7,11,10,6,8,12,0,4,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step349817 : Forces 13 101 14 [1,2,0,7,11,10,6,8,12,13,4,5] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step254717 : Forces 13 101 13 [1,2,0,7,11,10,6,8,12,0,4,5] [] Required := by
  refine splitGap ?_ step349815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254718 : Forces 13 101 13 [1,2,0,7,11,10,6,8,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167474 : Forces 13 101 12 [1,2,0,7,11,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step254715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254717⟩, step254718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254719 : Forces 13 101 13 [1,2,0,7,0,10,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254720 : Forces 13 101 13 [1,2,12,7,0,10,6,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step254721 : Forces 13 101 13 [1,2,0,7,12,10,6,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254722 : Forces 13 101 13 [1,2,0,7,0,10,6,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167475 : Forces 13 101 12 [1,2,0,7,0,10,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254720⟩, True.intro⟩, step254721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254723 : Forces 13 101 13 [1,2,0,7,0,10,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254724 : Forces 13 101 13 [1,2,12,7,0,10,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349818 : Forces 13 101 14 [1,2,0,7,12,10,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349819 : Forces 13 101 14 [1,2,13,7,12,10,6,8,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349820 : Forces 13 101 14 [1,2,0,7,12,10,6,8,13,11,4,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step254725 : Forces 13 101 13 [1,2,0,7,12,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step349818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254726 : Forces 13 101 13 [1,2,0,7,0,10,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167476 : Forces 13 101 12 [1,2,0,7,0,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254724⟩, True.intro⟩, step254725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101837 : Forces 13 101 11 [1,2,0,7,0,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167473⟩, True.intro⟩, step167474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167475⟩, step167476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167477 : Forces 13 101 12 [1,2,0,7,0,0,6,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167478 : Forces 13 101 12 [1,2,11,7,0,0,6,8,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step167479 : Forces 13 101 12 [1,2,0,7,11,0,6,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254727 : Forces 13 101 13 [1,2,0,7,0,11,6,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254728 : Forces 13 101 13 [1,2,12,7,0,11,6,8,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349821 : Forces 13 101 14 [1,2,0,7,12,11,6,8,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349822 : Forces 13 101 14 [1,2,13,7,12,11,6,8,10,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step349823 : Forces 13 101 14 [1,2,0,7,12,11,6,8,10,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step254729 : Forces 13 101 13 [1,2,0,7,12,11,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step349821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254730 : Forces 13 101 13 [1,2,0,7,0,11,6,8,10,12,4,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step167480 : Forces 13 101 12 [1,2,0,7,0,11,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254728⟩, True.intro⟩, step254729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167481 : Forces 13 101 12 [1,2,0,7,0,0,6,8,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101838 : Forces 13 101 11 [1,2,0,7,0,0,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167478⟩, True.intro⟩, step167479⟩, step167480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101839 : Forces 13 101 11 [1,2,0,7,0,0,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51304 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101835⟩, True.intro⟩, step101836⟩, step101837⟩, True.intro⟩, True.intro⟩, step101838⟩, step101839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22890 : Forces 13 101 9 [1,2,0,7,0,0,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51304
  decide +kernel

theorem step101840 : Forces 13 101 11 [1,2,0,7,0,0,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101841 : Forces 13 101 11 [1,2,10,7,0,0,6,0,8,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step167482 : Forces 13 101 12 [1,2,0,7,10,0,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167483 : Forces 13 101 12 [1,2,11,7,10,0,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step167484 : Forces 13 101 12 [1,2,0,7,10,11,6,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step167485 : Forces 13 101 12 [1,2,0,7,10,0,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step254731 : Forces 13 101 13 [1,2,0,7,10,0,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254732 : Forces 13 101 13 [1,2,12,7,10,0,6,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254733 : Forces 13 101 13 [1,2,0,7,10,12,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step254734 : Forces 13 101 13 [1,2,0,7,10,0,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167486 : Forces 13 101 12 [1,2,0,7,10,0,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254732⟩, True.intro⟩, True.intro⟩, step254733⟩, True.intro⟩, step254734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101842 : Forces 13 101 11 [1,2,0,7,10,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167483⟩, True.intro⟩, True.intro⟩, step167484⟩, True.intro⟩, step167485⟩, True.intro⟩, step167486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167487 : Forces 13 101 12 [1,2,0,7,0,10,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167488 : Forces 13 101 12 [1,2,11,7,0,10,6,0,8,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step254735 : Forces 13 101 13 [1,2,0,7,11,10,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254736 : Forces 13 101 13 [1,2,12,7,11,10,6,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step254737 : Forces 13 101 13 [1,2,0,7,11,10,6,12,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254738 : Forces 13 101 13 [1,2,0,7,11,10,6,0,8,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167489 : Forces 13 101 12 [1,2,0,7,11,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254737⟩, True.intro⟩, step254738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254739 : Forces 13 101 13 [1,2,0,7,0,10,6,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254740 : Forces 13 101 13 [1,2,12,7,0,10,6,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step254741 : Forces 13 101 13 [1,2,0,7,12,10,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254742 : Forces 13 101 13 [1,2,0,7,0,10,6,11,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167490 : Forces 13 101 12 [1,2,0,7,0,10,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254740⟩, True.intro⟩, step254741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254743 : Forces 13 101 13 [1,2,0,7,0,10,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254744 : Forces 13 101 13 [1,2,12,7,0,10,6,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254745 : Forces 13 101 13 [1,2,0,7,12,10,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step254746 : Forces 13 101 13 [1,2,0,7,0,10,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167491 : Forces 13 101 12 [1,2,0,7,0,10,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254744⟩, True.intro⟩, step254745⟩, True.intro⟩, True.intro⟩, step254746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101843 : Forces 13 101 11 [1,2,0,7,0,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167488⟩, True.intro⟩, step167489⟩, True.intro⟩, True.intro⟩, step167490⟩, True.intro⟩, step167491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167492 : Forces 13 101 12 [1,2,0,7,0,0,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167493 : Forces 13 101 12 [1,2,11,7,0,0,6,10,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step167494 : Forces 13 101 12 [1,2,0,7,11,0,6,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254747 : Forces 13 101 13 [1,2,0,7,0,11,6,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254748 : Forces 13 101 13 [1,2,12,7,0,11,6,10,8,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491e3148)] ?_
  decide +kernel

theorem step349824 : Forces 13 101 14 [1,2,0,7,12,11,6,10,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349825 : Forces 13 101 14 [1,2,13,7,12,11,6,10,8,0,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step349826 : Forces 13 101 14 [1,2,0,7,12,11,6,10,8,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step254749 : Forces 13 101 13 [1,2,0,7,12,11,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step349824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254750 : Forces 13 101 13 [1,2,0,7,0,11,6,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167495 : Forces 13 101 12 [1,2,0,7,0,11,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254748⟩, True.intro⟩, step254749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167496 : Forces 13 101 12 [1,2,0,7,0,0,6,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101844 : Forces 13 101 11 [1,2,0,7,0,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167493⟩, True.intro⟩, step167494⟩, step167495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167497 : Forces 13 101 12 [1,2,0,7,0,0,6,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step167498 : Forces 13 101 12 [1,2,11,7,0,0,6,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167499 : Forces 13 101 12 [1,2,0,7,11,0,6,0,8,10,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167500 : Forces 13 101 12 [1,2,0,7,0,11,6,0,8,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step167501 : Forces 13 101 12 [1,2,0,7,0,0,6,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101845 : Forces 13 101 11 [1,2,0,7,0,0,6,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step167497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167498⟩, True.intro⟩, step167499⟩, step167500⟩, True.intro⟩, step167501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51305 : Forces 13 101 10 [1,2,0,7,0,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101841⟩, True.intro⟩, step101842⟩, step101843⟩, True.intro⟩, step101844⟩, True.intro⟩, step101845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22891 : Forces 13 101 9 [1,2,0,7,0,0,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51305
  decide +kernel

theorem step101846 : Forces 13 101 11 [1,2,0,7,0,0,6,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101847 : Forces 13 101 11 [1,2,10,7,0,0,6,0,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step101848 : Forces 13 101 11 [1,2,0,7,10,0,6,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step167502 : Forces 13 101 12 [1,2,0,7,0,10,6,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167503 : Forces 13 101 12 [1,2,11,7,0,10,6,0,0,8,4,5] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step349827 : Forces 13 101 14 [1,2,0,7,11,10,6,0,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349828 : Forces 13 101 14 [1,2,13,7,11,10,6,0,0,8,4,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step404283 : Forces 13 101 15 [1,2,0,7,11,10,6,13,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404284 : Forces 13 101 15 [1,2,14,7,11,10,6,13,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404285 : Forces 13 101 15 [1,2,0,7,11,10,6,13,14,8,4,5] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step349829 : Forces 13 101 14 [1,2,0,7,11,10,6,13,0,8,4,5] [] Required := by
  refine splitGap ?_ step404283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349830 : Forces 13 101 14 [1,2,0,7,11,10,6,0,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step254751 : Forces 13 101 13 [1,2,0,7,11,10,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step349827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349829⟩, step349830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167504 : Forces 13 101 12 [1,2,0,7,11,10,6,0,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254751
  decide +kernel

theorem step167505 : Forces 13 101 12 [1,2,0,7,0,10,6,11,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step167506 : Forces 13 101 12 [1,2,0,7,0,10,6,0,11,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step101849 : Forces 13 101 11 [1,2,0,7,0,10,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step167502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167503⟩, True.intro⟩, step167504⟩, True.intro⟩, True.intro⟩, step167505⟩, step167506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167507 : Forces 13 101 12 [1,2,0,7,0,0,6,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step167508 : Forces 13 101 12 [1,2,11,7,0,0,6,10,0,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step349831 : Forces 13 101 14 [1,2,0,7,11,0,6,10,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349832 : Forces 13 101 14 [1,2,13,7,11,0,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404286 : Forces 13 101 15 [1,2,0,7,11,13,6,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404287 : Forces 13 101 15 [1,2,14,7,11,13,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404288 : Forces 13 101 15 [1,2,0,7,11,13,6,10,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349833 : Forces 13 101 14 [1,2,0,7,11,13,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step404286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349834 : Forces 13 101 14 [1,2,0,7,11,0,6,10,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step254752 : Forces 13 101 13 [1,2,0,7,11,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step349831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349832⟩, True.intro⟩, True.intro⟩, step349833⟩, True.intro⟩, True.intro⟩, step349834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167509 : Forces 13 101 12 [1,2,0,7,11,0,6,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254752
  decide +kernel

theorem step167510 : Forces 13 101 12 [1,2,0,7,0,11,6,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167511 : Forces 13 101 12 [1,2,0,7,0,0,6,10,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101850 : Forces 13 101 11 [1,2,0,7,0,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step167507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167508⟩, True.intro⟩, step167509⟩, step167510⟩, True.intro⟩, True.intro⟩, step167511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167512 : Forces 13 101 12 [1,2,0,7,0,0,6,0,10,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step167513 : Forces 13 101 12 [1,2,11,7,0,0,6,0,10,8,4,5] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step167514 : Forces 13 101 12 [1,2,0,7,11,0,6,0,10,8,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167515 : Forces 13 101 12 [1,2,0,7,0,11,6,0,10,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167516 : Forces 13 101 12 [1,2,0,7,0,0,6,11,10,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101851 : Forces 13 101 11 [1,2,0,7,0,0,6,0,10,8,4,5] [] Required := by
  refine splitGap ?_ step167512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167513⟩, True.intro⟩, step167514⟩, step167515⟩, True.intro⟩, step167516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51306 : Forces 13 101 10 [1,2,0,7,0,0,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101847⟩, True.intro⟩, step101848⟩, step101849⟩, True.intro⟩, step101850⟩, step101851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22892 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51306
  decide +kernel

theorem step10647 : Forces 13 101 8 [1,2,0,7,0,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22887⟩, True.intro⟩, step22888⟩, step22889⟩, True.intro⟩, step22890⟩, step22891⟩, step22892⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
