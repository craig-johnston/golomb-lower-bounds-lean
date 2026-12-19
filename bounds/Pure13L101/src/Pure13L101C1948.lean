import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95728 : Forces 13 101 10 [3,1,0,0,7,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95729 : Forces 13 101 10 [3,1,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step160258 : Forces 13 101 11 [3,1,0,9,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step160259 : Forces 13 101 11 [3,1,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step244590 : Forces 13 101 12 [3,1,0,9,7,10,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244591 : Forces 13 101 12 [3,1,11,9,7,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step244592 : Forces 13 101 12 [3,1,0,9,7,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340676 : Forces 13 101 13 [3,1,0,9,7,10,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340677 : Forces 13 101 13 [3,1,12,9,7,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step340678 : Forces 13 101 13 [3,1,0,9,7,10,5,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step340679 : Forces 13 101 13 [3,1,0,9,7,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step244593 : Forces 13 101 12 [3,1,0,9,7,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step340676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340678⟩, True.intro⟩, step340679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244594 : Forces 13 101 12 [3,1,0,9,7,10,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160260 : Forces 13 101 11 [3,1,0,9,7,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244592⟩, step244593⟩, step244594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244595 : Forces 13 101 12 [3,1,0,9,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244596 : Forces 13 101 12 [3,1,11,9,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step244597 : Forces 13 101 12 [3,1,0,9,7,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step340680 : Forces 13 101 13 [3,1,0,9,7,0,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340681 : Forces 13 101 13 [3,1,12,9,7,0,5,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step399434 : Forces 13 101 14 [3,1,0,9,7,12,5,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399435 : Forces 13 101 14 [3,1,13,9,7,12,5,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step399436 : Forces 13 101 14 [3,1,0,9,7,12,5,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340682 : Forces 13 101 13 [3,1,0,9,7,12,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step399434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399437 : Forces 13 101 14 [3,1,0,9,7,0,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399438 : Forces 13 101 14 [3,1,13,9,7,0,5,10,11,12,6,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step399439 : Forces 13 101 14 [3,1,0,9,7,13,5,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step340683 : Forces 13 101 13 [3,1,0,9,7,0,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step399437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399438⟩, True.intro⟩, True.intro⟩, step399439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244598 : Forces 13 101 12 [3,1,0,9,7,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step340680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340681⟩, True.intro⟩, True.intro⟩, step340682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340684 : Forces 13 101 13 [3,1,0,9,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340685 : Forces 13 101 13 [3,1,12,9,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step340686 : Forces 13 101 13 [3,1,0,9,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step399440 : Forces 13 101 14 [3,1,0,9,7,0,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399441 : Forces 13 101 14 [3,1,13,9,7,0,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399442 : Forces 13 101 14 [3,1,0,9,7,13,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step340687 : Forces 13 101 13 [3,1,0,9,7,0,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step399440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399441⟩, True.intro⟩, True.intro⟩, step399442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244599 : Forces 13 101 12 [3,1,0,9,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step340684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340685⟩, True.intro⟩, True.intro⟩, step340686⟩, True.intro⟩, True.intro⟩, step340687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160261 : Forces 13 101 11 [3,1,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244596⟩, True.intro⟩, True.intro⟩, step244597⟩, True.intro⟩, True.intro⟩, step244598⟩, step244599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244600 : Forces 13 101 12 [3,1,0,9,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244601 : Forces 13 101 12 [3,1,11,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step244602 : Forces 13 101 12 [3,1,0,9,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244603 : Forces 13 101 12 [3,1,0,9,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340688 : Forces 13 101 13 [3,1,0,9,7,0,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340689 : Forces 13 101 13 [3,1,12,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step340690 : Forces 13 101 13 [3,1,0,9,7,12,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step340691 : Forces 13 101 13 [3,1,0,9,7,0,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244604 : Forces 13 101 12 [3,1,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step340688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340689⟩, True.intro⟩, True.intro⟩, step340690⟩, True.intro⟩, step340691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160262 : Forces 13 101 11 [3,1,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244601⟩, True.intro⟩, True.intro⟩, step244602⟩, True.intro⟩, step244603⟩, True.intro⟩, step244604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160263 : Forces 13 101 11 [3,1,0,9,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step95730 : Forces 13 101 10 [3,1,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160259⟩, True.intro⟩, True.intro⟩, step160260⟩, True.intro⟩, step160261⟩, step160262⟩, step160263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160264 : Forces 13 101 11 [3,1,0,0,7,9,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step160265 : Forces 13 101 11 [3,1,10,0,7,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244605 : Forces 13 101 12 [3,1,0,10,7,9,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244606 : Forces 13 101 12 [3,1,11,10,7,9,5,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step244607 : Forces 13 101 12 [3,1,0,10,7,9,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step340692 : Forces 13 101 13 [3,1,0,10,7,9,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340693 : Forces 13 101 13 [3,1,12,10,7,9,5,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340694 : Forces 13 101 13 [3,1,0,10,7,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340695 : Forces 13 101 13 [3,1,0,10,7,9,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step244608 : Forces 13 101 12 [3,1,0,10,7,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step340692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340694⟩, True.intro⟩, step340695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244609 : Forces 13 101 12 [3,1,0,10,7,9,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160266 : Forces 13 101 11 [3,1,0,10,7,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244607⟩, step244608⟩, step244609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244610 : Forces 13 101 12 [3,1,0,0,7,9,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244611 : Forces 13 101 12 [3,1,11,0,7,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340696 : Forces 13 101 13 [3,1,0,11,7,9,5,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340697 : Forces 13 101 13 [3,1,12,11,7,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step340698 : Forces 13 101 13 [3,1,0,11,7,9,5,10,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step340699 : Forces 13 101 13 [3,1,0,11,7,9,5,10,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244612 : Forces 13 101 12 [3,1,0,11,7,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step340696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340698⟩, step340699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244613 : Forces 13 101 12 [3,1,0,0,7,9,5,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step340700 : Forces 13 101 13 [3,1,0,0,7,9,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step340701 : Forces 13 101 13 [3,1,12,0,7,9,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340702 : Forces 13 101 13 [3,1,0,12,7,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340703 : Forces 13 101 13 [3,1,0,0,7,9,5,10,12,11,6,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step244614 : Forces 13 101 12 [3,1,0,0,7,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step340700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340701⟩, step340702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160267 : Forces 13 101 11 [3,1,0,0,7,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244611⟩, step244612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244613⟩, step244614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244615 : Forces 13 101 12 [3,1,0,0,7,9,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244616 : Forces 13 101 12 [3,1,11,0,7,9,5,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step340704 : Forces 13 101 13 [3,1,0,11,7,9,5,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340705 : Forces 13 101 13 [3,1,12,11,7,9,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340706 : Forces 13 101 13 [3,1,0,11,7,9,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step340707 : Forces 13 101 13 [3,1,0,11,7,9,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244617 : Forces 13 101 12 [3,1,0,11,7,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step340704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340706⟩, True.intro⟩, step340707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244618 : Forces 13 101 12 [3,1,0,0,7,9,5,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step244619 : Forces 13 101 12 [3,1,0,0,7,9,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step160268 : Forces 13 101 11 [3,1,0,0,7,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244616⟩, step244617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244618⟩, True.intro⟩, step244619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160269 : Forces 13 101 11 [3,1,0,0,7,9,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step95731 : Forces 13 101 10 [3,1,0,0,7,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160265⟩, step160266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160267⟩, step160268⟩, step160269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160270 : Forces 13 101 11 [3,1,0,0,7,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160271 : Forces 13 101 11 [3,1,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step244620 : Forces 13 101 12 [3,1,0,10,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244621 : Forces 13 101 12 [3,1,11,10,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step340708 : Forces 13 101 13 [3,1,0,10,7,11,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340709 : Forces 13 101 13 [3,1,12,10,7,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399443 : Forces 13 101 14 [3,1,0,10,7,11,5,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399444 : Forces 13 101 14 [3,1,13,10,7,11,5,9,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step399445 : Forces 13 101 14 [3,1,0,10,7,11,5,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340710 : Forces 13 101 13 [3,1,0,10,7,11,5,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step399443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340711 : Forces 13 101 13 [3,1,0,10,7,11,5,9,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step244622 : Forces 13 101 12 [3,1,0,10,7,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step340708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340710⟩, step340711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340712 : Forces 13 101 13 [3,1,0,10,7,0,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step443690 : Forces 13 101 16 [3,1,12,10,7,0,5,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443691 : Forces 13 101 16 [3,1,12,10,7,15,5,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step443692 : Forces 13 101 16 [3,1,12,10,7,0,5,9,11,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430390 : Forces 13 101 15 [3,1,12,10,7,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step443690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399446 : Forces 13 101 14 [3,1,12,10,7,0,5,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step430390
  decide +kernel

theorem step340713 : Forces 13 101 13 [3,1,12,10,7,0,5,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step399446
  decide +kernel

theorem step340714 : Forces 13 101 13 [3,1,0,10,7,12,5,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step340715 : Forces 13 101 13 [3,1,0,10,7,0,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244623 : Forces 13 101 12 [3,1,0,10,7,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step340712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340713⟩, True.intro⟩, True.intro⟩, step340714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244624 : Forces 13 101 12 [3,1,0,10,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160272 : Forces 13 101 11 [3,1,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244621⟩, True.intro⟩, True.intro⟩, step244622⟩, True.intro⟩, True.intro⟩, step244623⟩, step244624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244625 : Forces 13 101 12 [3,1,0,0,7,10,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244626 : Forces 13 101 12 [3,1,11,0,7,10,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340716 : Forces 13 101 13 [3,1,0,11,7,10,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340717 : Forces 13 101 13 [3,1,12,11,7,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step399447 : Forces 13 101 14 [3,1,0,11,7,10,5,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399448 : Forces 13 101 14 [3,1,13,11,7,10,5,9,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step399449 : Forces 13 101 14 [3,1,0,11,7,10,5,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340718 : Forces 13 101 13 [3,1,0,11,7,10,5,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step399447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340719 : Forces 13 101 13 [3,1,0,11,7,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244627 : Forces 13 101 12 [3,1,0,11,7,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step340716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340718⟩, step340719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340720 : Forces 13 101 13 [3,1,0,0,7,10,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340721 : Forces 13 101 13 [3,1,12,0,7,10,5,9,11,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step399450 : Forces 13 101 14 [3,1,0,12,7,10,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399451 : Forces 13 101 14 [3,1,13,12,7,10,5,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step399452 : Forces 13 101 14 [3,1,0,12,7,10,5,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340722 : Forces 13 101 13 [3,1,0,12,7,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step399450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340723 : Forces 13 101 13 [3,1,0,0,7,10,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244628 : Forces 13 101 12 [3,1,0,0,7,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step340720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340721⟩, step340722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244629 : Forces 13 101 12 [3,1,0,0,7,10,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160273 : Forces 13 101 11 [3,1,0,0,7,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244626⟩, step244627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244628⟩, step244629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244630 : Forces 13 101 12 [3,1,0,0,7,0,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step399453 : Forces 13 101 14 [3,1,11,0,7,0,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step399454 : Forces 13 101 14 [3,1,11,13,7,0,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step449027 : Forces 13 101 17 [3,1,11,0,7,13,5,9,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449028 : Forces 13 101 17 [3,1,11,16,7,13,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step449029 : Forces 13 101 17 [3,1,11,0,7,13,5,9,10,16,6,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step443693 : Forces 13 101 16 [3,1,11,0,7,13,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step449027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430391 : Forces 13 101 15 [3,1,11,0,7,13,5,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443693
  decide +kernel

theorem step399455 : Forces 13 101 14 [3,1,11,0,7,13,5,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step430391
  decide +kernel

theorem step399456 : Forces 13 101 14 [3,1,11,0,7,0,5,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340724 : Forces 13 101 13 [3,1,11,0,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step399453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399454⟩, True.intro⟩, step399455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244631 : Forces 13 101 12 [3,1,11,0,7,0,5,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step340724
  decide +kernel

theorem step340725 : Forces 13 101 13 [3,1,0,11,7,0,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340726 : Forces 13 101 13 [3,1,12,11,7,0,5,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step340727 : Forces 13 101 13 [3,1,0,11,7,12,5,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step340728 : Forces 13 101 13 [3,1,0,11,7,0,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244632 : Forces 13 101 12 [3,1,0,11,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step340725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340726⟩, True.intro⟩, True.intro⟩, step340727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340729 : Forces 13 101 13 [3,1,0,0,7,11,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340730 : Forces 13 101 13 [3,1,12,0,7,11,5,9,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340731 : Forces 13 101 13 [3,1,0,12,7,11,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step340732 : Forces 13 101 13 [3,1,0,0,7,11,5,9,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step244633 : Forces 13 101 12 [3,1,0,0,7,11,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step340729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340730⟩, step340731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244634 : Forces 13 101 12 [3,1,0,0,7,0,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160274 : Forces 13 101 11 [3,1,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step244630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244631⟩, step244632⟩, True.intro⟩, step244633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244635 : Forces 13 101 12 [3,1,0,0,7,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244636 : Forces 13 101 12 [3,1,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step244637 : Forces 13 101 12 [3,1,0,11,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244638 : Forces 13 101 12 [3,1,0,0,7,11,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step340733 : Forces 13 101 13 [3,1,0,0,7,0,5,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step340734 : Forces 13 101 13 [3,1,12,0,7,0,5,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340735 : Forces 13 101 13 [3,1,0,12,7,0,5,9,11,10,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step340736 : Forces 13 101 13 [3,1,0,0,7,12,5,9,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step244639 : Forces 13 101 12 [3,1,0,0,7,0,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step340733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340734⟩, step340735⟩, True.intro⟩, step340736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160275 : Forces 13 101 11 [3,1,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step244635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244636⟩, step244637⟩, True.intro⟩, step244638⟩, True.intro⟩, True.intro⟩, step244639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95732 : Forces 13 101 10 [3,1,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step160270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160271⟩, step160272⟩, True.intro⟩, step160273⟩, True.intro⟩, True.intro⟩, step160274⟩, step160275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160276 : Forces 13 101 11 [3,1,0,0,7,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step340737 : Forces 13 101 13 [3,1,10,0,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step340738 : Forces 13 101 13 [3,1,10,12,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step399457 : Forces 13 101 14 [3,1,10,0,7,12,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step399458 : Forces 13 101 14 [3,1,10,13,7,12,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step443694 : Forces 13 101 16 [3,1,10,0,7,12,5,13,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443695 : Forces 13 101 16 [3,1,10,15,7,12,5,13,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step443696 : Forces 13 101 16 [3,1,10,0,7,12,5,13,9,15,6,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step430392 : Forces 13 101 15 [3,1,10,0,7,12,5,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step443694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399459 : Forces 13 101 14 [3,1,10,0,7,12,5,13,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430392
  decide +kernel

theorem step399460 : Forces 13 101 14 [3,1,10,0,7,12,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340739 : Forces 13 101 13 [3,1,10,0,7,12,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step399457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399459⟩, True.intro⟩, step399460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399461 : Forces 13 101 14 [3,1,10,0,7,0,5,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step443697 : Forces 13 101 16 [3,1,10,13,7,0,5,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443698 : Forces 13 101 16 [3,1,10,13,7,15,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step443699 : Forces 13 101 16 [3,1,10,13,7,0,5,12,9,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430393 : Forces 13 101 15 [3,1,10,13,7,0,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step443697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399462 : Forces 13 101 14 [3,1,10,13,7,0,5,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430393
  decide +kernel

theorem step443700 : Forces 13 101 16 [3,1,10,0,7,13,5,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443701 : Forces 13 101 16 [3,1,10,15,7,13,5,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step443702 : Forces 13 101 16 [3,1,10,0,7,13,5,12,9,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step430394 : Forces 13 101 15 [3,1,10,0,7,13,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step443700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399463 : Forces 13 101 14 [3,1,10,0,7,13,5,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430394
  decide +kernel

theorem step399464 : Forces 13 101 14 [3,1,10,0,7,0,5,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340740 : Forces 13 101 13 [3,1,10,0,7,0,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step399461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399462⟩, True.intro⟩, step399463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399465 : Forces 13 101 14 [3,1,10,0,7,0,5,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step399466 : Forces 13 101 14 [3,1,10,13,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step399467 : Forces 13 101 14 [3,1,10,0,7,13,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step399468 : Forces 13 101 14 [3,1,10,0,7,0,5,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step340741 : Forces 13 101 13 [3,1,10,0,7,0,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step399465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399466⟩, True.intro⟩, step399467⟩, True.intro⟩, step399468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244640 : Forces 13 101 12 [3,1,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step340737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step340738⟩, True.intro⟩, step340739⟩, True.intro⟩, step340740⟩, True.intro⟩, step340741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160277 : Forces 13 101 11 [3,1,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step244640
  decide +kernel

theorem step244641 : Forces 13 101 12 [3,1,0,10,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244642 : Forces 13 101 12 [3,1,11,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step340742 : Forces 13 101 13 [3,1,0,10,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340743 : Forces 13 101 13 [3,1,12,10,7,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340744 : Forces 13 101 13 [3,1,0,10,7,11,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340745 : Forces 13 101 13 [3,1,0,10,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step244643 : Forces 13 101 12 [3,1,0,10,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step340742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340744⟩, True.intro⟩, step340745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340746 : Forces 13 101 13 [3,1,0,10,7,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340747 : Forces 13 101 13 [3,1,12,10,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340748 : Forces 13 101 13 [3,1,0,10,7,12,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step340749 : Forces 13 101 13 [3,1,0,10,7,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244644 : Forces 13 101 12 [3,1,0,10,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step340746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340747⟩, True.intro⟩, True.intro⟩, step340748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244645 : Forces 13 101 12 [3,1,0,10,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160278 : Forces 13 101 11 [3,1,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244642⟩, True.intro⟩, True.intro⟩, step244643⟩, True.intro⟩, step244644⟩, True.intro⟩, step244645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244646 : Forces 13 101 12 [3,1,0,0,7,10,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244647 : Forces 13 101 12 [3,1,11,0,7,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340750 : Forces 13 101 13 [3,1,0,11,7,10,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340751 : Forces 13 101 13 [3,1,12,11,7,10,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step340752 : Forces 13 101 13 [3,1,0,11,7,10,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step340753 : Forces 13 101 13 [3,1,0,11,7,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244648 : Forces 13 101 12 [3,1,0,11,7,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step340750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340752⟩, True.intro⟩, step340753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340754 : Forces 13 101 13 [3,1,0,0,7,10,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340755 : Forces 13 101 13 [3,1,12,0,7,10,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399469 : Forces 13 101 14 [3,1,0,12,7,10,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399470 : Forces 13 101 14 [3,1,13,12,7,10,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step399471 : Forces 13 101 14 [3,1,0,12,7,10,5,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340756 : Forces 13 101 13 [3,1,0,12,7,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step399469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340757 : Forces 13 101 13 [3,1,0,0,7,10,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244649 : Forces 13 101 12 [3,1,0,0,7,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step340754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340755⟩, step340756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244650 : Forces 13 101 12 [3,1,0,0,7,10,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160279 : Forces 13 101 11 [3,1,0,0,7,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244647⟩, step244648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244649⟩, True.intro⟩, step244650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244651 : Forces 13 101 12 [3,1,0,0,7,0,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244652 : Forces 13 101 12 [3,1,11,0,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340758 : Forces 13 101 13 [3,1,0,11,7,0,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340759 : Forces 13 101 13 [3,1,12,11,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step340760 : Forces 13 101 13 [3,1,0,11,7,12,5,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step340761 : Forces 13 101 13 [3,1,0,11,7,0,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244653 : Forces 13 101 12 [3,1,0,11,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step340758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340759⟩, True.intro⟩, True.intro⟩, step340760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340762 : Forces 13 101 13 [3,1,0,0,7,11,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340763 : Forces 13 101 13 [3,1,12,0,7,11,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340764 : Forces 13 101 13 [3,1,0,12,7,11,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step340765 : Forces 13 101 13 [3,1,0,0,7,11,5,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step244654 : Forces 13 101 12 [3,1,0,0,7,11,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step340762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340763⟩, step340764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244655 : Forces 13 101 12 [3,1,0,0,7,0,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160280 : Forces 13 101 11 [3,1,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step244651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244652⟩, step244653⟩, True.intro⟩, step244654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244656 : Forces 13 101 12 [3,1,0,0,7,0,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244657 : Forces 13 101 12 [3,1,11,0,7,0,5,0,9,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step244658 : Forces 13 101 12 [3,1,0,11,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244659 : Forces 13 101 12 [3,1,0,0,7,11,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step244660 : Forces 13 101 12 [3,1,0,0,7,0,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step160281 : Forces 13 101 11 [3,1,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step244656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244657⟩, step244658⟩, True.intro⟩, step244659⟩, True.intro⟩, step244660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95733 : Forces 13 101 10 [3,1,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step160276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160277⟩, step160278⟩, True.intro⟩, step160279⟩, True.intro⟩, step160280⟩, True.intro⟩, step160281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160282 : Forces 13 101 11 [3,1,0,0,7,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160283 : Forces 13 101 11 [3,1,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0xca6420e3c731458841842082102),(1,p 0xaa2420e3c63142908),(2,p 0x2689083863182108)] ?_
  decide +kernel

theorem step160284 : Forces 13 101 11 [3,1,0,10,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160285 : Forces 13 101 11 [3,1,0,0,7,10,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160286 : Forces 13 101 11 [3,1,0,0,7,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step244661 : Forces 13 101 12 [3,1,0,0,7,0,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244662 : Forces 13 101 12 [3,1,11,0,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step340766 : Forces 13 101 13 [3,1,0,11,7,0,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340767 : Forces 13 101 13 [3,1,12,11,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step340768 : Forces 13 101 13 [3,1,0,11,7,12,5,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340769 : Forces 13 101 13 [3,1,0,11,7,0,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244663 : Forces 13 101 12 [3,1,0,11,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step340766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340767⟩, True.intro⟩, True.intro⟩, step340768⟩, True.intro⟩, step340769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340770 : Forces 13 101 13 [3,1,0,0,7,11,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step340771 : Forces 13 101 13 [3,1,12,0,7,11,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340772 : Forces 13 101 13 [3,1,0,12,7,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step340773 : Forces 13 101 13 [3,1,0,0,7,11,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244664 : Forces 13 101 12 [3,1,0,0,7,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step340770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340771⟩, step340772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340774 : Forces 13 101 13 [3,1,0,0,7,0,5,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step340775 : Forces 13 101 13 [3,1,12,0,7,0,5,11,10,9,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340776 : Forces 13 101 13 [3,1,0,12,7,0,5,11,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step340777 : Forces 13 101 13 [3,1,0,0,7,12,5,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step244665 : Forces 13 101 12 [3,1,0,0,7,0,5,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step340774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340775⟩, step340776⟩, True.intro⟩, step340777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160287 : Forces 13 101 11 [3,1,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step244661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244662⟩, step244663⟩, True.intro⟩, step244664⟩, True.intro⟩, step244665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95734 : Forces 13 101 10 [3,1,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step160282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160283⟩, step160284⟩, True.intro⟩, step160285⟩, True.intro⟩, step160286⟩, step160287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46662 : Forces 13 101 9 [3,1,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95729⟩, step95730⟩, True.intro⟩, step95731⟩, True.intro⟩, step95732⟩, step95733⟩, step95734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20398 : Forces 13 101 8 [3,1,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46662
  decide +kernel

end Pure13L101
