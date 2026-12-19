import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32623 : Forces 13 101 9 [1,3,0,0,0,6,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32624 : Forces 13 101 9 [1,3,8,0,0,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step127056 : Forces 13 101 11 [1,3,0,8,0,6,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step127057 : Forces 13 101 11 [1,3,10,8,0,6,5,0,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x32aa6420e21061e3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step291671 : Forces 13 101 13 [1,3,0,8,10,6,5,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step291672 : Forces 13 101 13 [1,3,12,8,10,6,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step370468 : Forces 13 101 14 [1,3,0,8,10,6,5,12,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370469 : Forces 13 101 14 [1,3,13,8,10,6,5,12,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step414860 : Forces 13 101 15 [1,3,0,8,10,6,5,12,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414861 : Forces 13 101 15 [1,3,14,8,10,6,5,12,13,0,7,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step414862 : Forces 13 101 15 [1,3,0,8,10,6,5,12,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370470 : Forces 13 101 14 [1,3,0,8,10,6,5,12,13,0,7,2] [] Required := by
  refine splitGap ?_ step414860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414863 : Forces 13 101 15 [1,3,0,8,10,6,5,12,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414864 : Forces 13 101 15 [1,3,14,8,10,6,5,12,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436672 : Forces 13 101 16 [1,3,0,8,10,6,5,12,14,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436673 : Forces 13 101 16 [1,3,15,8,10,6,5,12,14,13,7,2] [] Required := by
  refine collision 1 5 8 12 36 ?_
  decide +kernel

theorem step414865 : Forces 13 101 15 [1,3,0,8,10,6,5,12,14,13,7,2] [] Required := by
  refine splitGap ?_ step436672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370471 : Forces 13 101 14 [1,3,0,8,10,6,5,12,0,13,7,2] [] Required := by
  refine splitGap ?_ step414863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291673 : Forces 13 101 13 [1,3,0,8,10,6,5,12,0,0,7,2] [] Required := by
  refine splitGap ?_ step370468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370470⟩, step370471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370472 : Forces 13 101 14 [1,3,0,8,10,6,5,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370473 : Forces 13 101 14 [1,3,13,8,10,6,5,0,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step370474 : Forces 13 101 14 [1,3,0,8,10,6,5,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step414866 : Forces 13 101 15 [1,3,0,8,10,6,5,0,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414867 : Forces 13 101 15 [1,3,14,8,10,6,5,0,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step414868 : Forces 13 101 15 [1,3,0,8,10,6,5,14,12,13,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step370475 : Forces 13 101 14 [1,3,0,8,10,6,5,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step414866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291674 : Forces 13 101 13 [1,3,0,8,10,6,5,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step370472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370474⟩, True.intro⟩, step370475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291675 : Forces 13 101 13 [1,3,0,8,10,6,5,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201285 : Forces 13 101 12 [1,3,0,8,10,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step291671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291673⟩, step291674⟩, step291675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127058 : Forces 13 101 11 [1,3,0,8,10,6,5,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201285
  decide +kernel

theorem step291676 : Forces 13 101 13 [1,3,0,8,0,6,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291677 : Forces 13 101 13 [1,3,12,8,0,6,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step370476 : Forces 13 101 14 [1,3,0,8,12,6,5,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370477 : Forces 13 101 14 [1,3,13,8,12,6,5,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step370478 : Forces 13 101 14 [1,3,0,8,12,6,5,10,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step370479 : Forces 13 101 14 [1,3,0,8,12,6,5,10,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291678 : Forces 13 101 13 [1,3,0,8,12,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step370476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370478⟩, step370479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370480 : Forces 13 101 14 [1,3,0,8,0,6,5,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370481 : Forces 13 101 14 [1,3,13,8,0,6,5,10,12,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step370482 : Forces 13 101 14 [1,3,0,8,13,6,5,10,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step370483 : Forces 13 101 14 [1,3,0,8,0,6,5,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291679 : Forces 13 101 13 [1,3,0,8,0,6,5,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step370480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370481⟩, True.intro⟩, step370482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291680 : Forces 13 101 13 [1,3,0,8,0,6,5,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201286 : Forces 13 101 12 [1,3,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291677⟩, True.intro⟩, step291678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291679⟩, step291680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127059 : Forces 13 101 11 [1,3,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201286
  decide +kernel

theorem step291681 : Forces 13 101 13 [1,3,0,8,0,6,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step370484 : Forces 13 101 14 [1,3,12,8,0,6,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step370485 : Forces 13 101 14 [1,3,12,8,13,6,5,0,10,0,7,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step370486 : Forces 13 101 14 [1,3,12,8,0,6,5,13,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step370487 : Forces 13 101 14 [1,3,12,8,0,6,5,0,10,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step291682 : Forces 13 101 13 [1,3,12,8,0,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step370484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370485⟩, True.intro⟩, True.intro⟩, step370486⟩, True.intro⟩, step370487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370488 : Forces 13 101 14 [1,3,0,8,12,6,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370489 : Forces 13 101 14 [1,3,13,8,12,6,5,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step370490 : Forces 13 101 14 [1,3,0,8,12,6,5,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step370491 : Forces 13 101 14 [1,3,0,8,12,6,5,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291683 : Forces 13 101 13 [1,3,0,8,12,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step370488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370490⟩, True.intro⟩, step370491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370492 : Forces 13 101 14 [1,3,0,8,0,6,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370493 : Forces 13 101 14 [1,3,13,8,0,6,5,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370494 : Forces 13 101 14 [1,3,0,8,13,6,5,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step370495 : Forces 13 101 14 [1,3,0,8,0,6,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291684 : Forces 13 101 13 [1,3,0,8,0,6,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step370492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370493⟩, True.intro⟩, step370494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370496 : Forces 13 101 14 [1,3,0,8,0,6,5,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370497 : Forces 13 101 14 [1,3,13,8,0,6,5,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step370498 : Forces 13 101 14 [1,3,0,8,13,6,5,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step414869 : Forces 13 101 15 [1,3,0,8,0,6,5,13,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414870 : Forces 13 101 15 [1,3,14,8,0,6,5,13,10,12,7,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step414871 : Forces 13 101 15 [1,3,0,8,14,6,5,13,10,12,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step370499 : Forces 13 101 14 [1,3,0,8,0,6,5,13,10,12,7,2] [] Required := by
  refine splitGap ?_ step414869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414870⟩, True.intro⟩, step414871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291685 : Forces 13 101 13 [1,3,0,8,0,6,5,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step370496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370497⟩, True.intro⟩, step370498⟩, True.intro⟩, True.intro⟩, step370499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201287 : Forces 13 101 12 [1,3,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291682⟩, True.intro⟩, step291683⟩, True.intro⟩, True.intro⟩, step291684⟩, True.intro⟩, step291685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127060 : Forces 13 101 11 [1,3,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201287
  decide +kernel

theorem step291686 : Forces 13 101 13 [1,3,0,8,0,6,5,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step291687 : Forces 13 101 13 [1,3,12,8,0,6,5,0,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xaa2420e21061a2948)] ?_
  decide +kernel

theorem step370500 : Forces 13 101 14 [1,3,0,8,12,6,5,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step370501 : Forces 13 101 14 [1,3,13,8,12,6,5,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370502 : Forces 13 101 14 [1,3,0,8,12,6,5,13,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370503 : Forces 13 101 14 [1,3,0,8,12,6,5,0,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step291688 : Forces 13 101 13 [1,3,0,8,12,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step370500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370502⟩, step370503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291689 : Forces 13 101 13 [1,3,0,8,0,6,5,12,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step370504 : Forces 13 101 14 [1,3,0,8,0,6,5,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370505 : Forces 13 101 14 [1,3,13,8,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370506 : Forces 13 101 14 [1,3,0,8,13,6,5,0,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414872 : Forces 13 101 15 [1,3,0,8,0,6,5,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414873 : Forces 13 101 15 [1,3,14,8,0,6,5,13,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414874 : Forces 13 101 15 [1,3,0,8,14,6,5,13,12,10,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step370507 : Forces 13 101 14 [1,3,0,8,0,6,5,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step414872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414873⟩, True.intro⟩, step414874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291690 : Forces 13 101 13 [1,3,0,8,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step370504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370505⟩, True.intro⟩, step370506⟩, True.intro⟩, True.intro⟩, step370507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201288 : Forces 13 101 12 [1,3,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step291686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291687⟩, True.intro⟩, step291688⟩, True.intro⟩, True.intro⟩, step291689⟩, step291690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127061 : Forces 13 101 11 [1,3,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step201288
  decide +kernel

theorem step69819 : Forces 13 101 10 [1,3,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step127056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127057⟩, True.intro⟩, step127058⟩, True.intro⟩, True.intro⟩, step127059⟩, step127060⟩, step127061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32625 : Forces 13 101 9 [1,3,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69819
  decide +kernel

theorem step127062 : Forces 13 101 11 [1,3,0,0,8,6,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step127063 : Forces 13 101 11 [1,3,10,0,8,6,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step291691 : Forces 13 101 13 [1,3,0,10,8,6,5,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step291692 : Forces 13 101 13 [1,3,12,10,8,6,5,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step370508 : Forces 13 101 14 [1,3,0,10,8,6,5,12,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370509 : Forces 13 101 14 [1,3,13,10,8,6,5,12,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step436674 : Forces 13 101 16 [1,3,0,10,8,6,5,12,13,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436675 : Forces 13 101 16 [1,3,15,10,8,6,5,12,13,0,7,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step436676 : Forces 13 101 16 [1,3,0,10,8,6,5,12,13,15,7,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step414875 : Forces 13 101 15 [1,3,0,10,8,6,5,12,13,0,7,2] [] Required := by
  refine splitGap ?_ step436674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370510 : Forces 13 101 14 [1,3,0,10,8,6,5,12,13,0,7,2] [] Required := by
  refine advance 4 6 ?_ step414875
  decide +kernel

theorem step370511 : Forces 13 101 14 [1,3,0,10,8,6,5,12,0,13,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4a521c318818c2),(6667,p 0x4a52)] ?_
  decide +kernel

theorem step291693 : Forces 13 101 13 [1,3,0,10,8,6,5,12,0,0,7,2] [] Required := by
  refine splitGap ?_ step370508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370510⟩, step370511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370512 : Forces 13 101 14 [1,3,0,10,8,6,5,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370513 : Forces 13 101 14 [1,3,13,10,8,6,5,0,12,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step370514 : Forces 13 101 14 [1,3,0,10,8,6,5,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step436677 : Forces 13 101 16 [1,3,0,10,8,6,5,0,12,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436678 : Forces 13 101 16 [1,3,15,10,8,6,5,0,12,13,7,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step436679 : Forces 13 101 16 [1,3,0,10,8,6,5,15,12,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step414876 : Forces 13 101 15 [1,3,0,10,8,6,5,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step436677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370515 : Forces 13 101 14 [1,3,0,10,8,6,5,0,12,13,7,2] [] Required := by
  refine advance 4 6 ?_ step414876
  decide +kernel

theorem step291694 : Forces 13 101 13 [1,3,0,10,8,6,5,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step370512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370514⟩, True.intro⟩, step370515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291695 : Forces 13 101 13 [1,3,0,10,8,6,5,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step201289 : Forces 13 101 12 [1,3,0,10,8,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step291691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291693⟩, step291694⟩, step291695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127064 : Forces 13 101 11 [1,3,0,10,8,6,5,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201289
  decide +kernel

theorem step291696 : Forces 13 101 13 [1,3,0,0,8,6,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step291697 : Forces 13 101 13 [1,3,12,0,8,6,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step370516 : Forces 13 101 14 [1,3,0,12,8,6,5,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370517 : Forces 13 101 14 [1,3,13,12,8,6,5,10,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step446017 : Forces 13 101 17 [1,3,0,12,8,6,5,10,13,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step446018 : Forces 13 101 17 [1,3,16,12,8,6,5,10,13,0,7,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step446019 : Forces 13 101 17 [1,3,0,12,8,6,5,10,13,16,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step436680 : Forces 13 101 16 [1,3,0,12,8,6,5,10,13,0,7,2] [] Required := by
  refine splitGap ?_ step446017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414877 : Forces 13 101 15 [1,3,0,12,8,6,5,10,13,0,7,2] [] Required := by
  refine advance 6 8 ?_ step436680
  decide +kernel

theorem step370518 : Forces 13 101 14 [1,3,0,12,8,6,5,10,13,0,7,2] [] Required := by
  refine advance 4 6 ?_ step414877
  decide +kernel

theorem step370519 : Forces 13 101 14 [1,3,0,12,8,6,5,10,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291698 : Forces 13 101 13 [1,3,0,12,8,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step370516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370518⟩, step370519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370520 : Forces 13 101 14 [1,3,0,0,8,6,5,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370521 : Forces 13 101 14 [1,3,13,0,8,6,5,10,12,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step370522 : Forces 13 101 14 [1,3,0,13,8,6,5,10,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step370523 : Forces 13 101 14 [1,3,0,0,8,6,5,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291699 : Forces 13 101 13 [1,3,0,0,8,6,5,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step370520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370521⟩, step370522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291700 : Forces 13 101 13 [1,3,0,0,8,6,5,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201290 : Forces 13 101 12 [1,3,0,0,8,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291697⟩, step291698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291699⟩, step291700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127065 : Forces 13 101 11 [1,3,0,0,8,6,5,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201290
  decide +kernel

theorem step291701 : Forces 13 101 13 [1,3,0,0,8,6,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step291702 : Forces 13 101 13 [1,3,12,0,8,6,5,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step370524 : Forces 13 101 14 [1,3,0,12,8,6,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step436681 : Forces 13 101 16 [1,3,13,12,8,6,5,0,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436682 : Forces 13 101 16 [1,3,13,12,8,6,5,15,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step436683 : Forces 13 101 16 [1,3,13,12,8,6,5,0,10,15,7,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step414878 : Forces 13 101 15 [1,3,13,12,8,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step436681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436682⟩, True.intro⟩, step436683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370525 : Forces 13 101 14 [1,3,13,12,8,6,5,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step414878
  decide +kernel

theorem step436684 : Forces 13 101 16 [1,3,0,12,8,6,5,13,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436685 : Forces 13 101 16 [1,3,15,12,8,6,5,13,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step436686 : Forces 13 101 16 [1,3,0,12,8,6,5,13,10,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step414879 : Forces 13 101 15 [1,3,0,12,8,6,5,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step436684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370526 : Forces 13 101 14 [1,3,0,12,8,6,5,13,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step414879
  decide +kernel

theorem step370527 : Forces 13 101 14 [1,3,0,12,8,6,5,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291703 : Forces 13 101 13 [1,3,0,12,8,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step370524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370526⟩, True.intro⟩, step370527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370528 : Forces 13 101 14 [1,3,0,0,8,6,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370529 : Forces 13 101 14 [1,3,13,0,8,6,5,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370530 : Forces 13 101 14 [1,3,0,13,8,6,5,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step370531 : Forces 13 101 14 [1,3,0,0,8,6,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291704 : Forces 13 101 13 [1,3,0,0,8,6,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step370528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370529⟩, step370530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291705 : Forces 13 101 13 [1,3,0,0,8,6,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step201291 : Forces 13 101 12 [1,3,0,0,8,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291702⟩, step291703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291704⟩, True.intro⟩, step291705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127066 : Forces 13 101 11 [1,3,0,0,8,6,5,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201291
  decide +kernel

theorem step127067 : Forces 13 101 11 [1,3,0,0,8,6,5,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69820 : Forces 13 101 10 [1,3,0,0,8,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step127062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127063⟩, step127064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127065⟩, step127066⟩, step127067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32626 : Forces 13 101 9 [1,3,0,0,8,6,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69820
  decide +kernel

theorem step127068 : Forces 13 101 11 [1,3,0,0,0,6,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step127069 : Forces 13 101 11 [1,3,10,0,0,6,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step291706 : Forces 13 101 13 [1,3,0,10,0,6,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291707 : Forces 13 101 13 [1,3,12,10,0,6,5,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step414880 : Forces 13 101 15 [1,3,0,10,12,6,5,8,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414881 : Forces 13 101 15 [1,3,14,10,12,6,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step414882 : Forces 13 101 15 [1,3,0,10,12,6,5,8,14,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step414883 : Forces 13 101 15 [1,3,0,10,12,6,5,8,0,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step370532 : Forces 13 101 14 [1,3,0,10,12,6,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step414880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414882⟩, step414883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291708 : Forces 13 101 13 [1,3,0,10,12,6,5,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370532
  decide +kernel

theorem step414884 : Forces 13 101 15 [1,3,0,10,0,6,5,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step436687 : Forces 13 101 16 [1,3,14,10,0,6,5,8,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436688 : Forces 13 101 16 [1,3,14,10,15,6,5,8,12,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step436689 : Forces 13 101 16 [1,3,14,10,0,6,5,8,12,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step414885 : Forces 13 101 15 [1,3,14,10,0,6,5,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step436687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414886 : Forces 13 101 15 [1,3,0,10,14,6,5,8,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step436690 : Forces 13 101 16 [1,3,0,10,0,6,5,8,12,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436691 : Forces 13 101 16 [1,3,15,10,0,6,5,8,12,14,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step436692 : Forces 13 101 16 [1,3,0,10,15,6,5,8,12,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step414887 : Forces 13 101 15 [1,3,0,10,0,6,5,8,12,14,7,2] [] Required := by
  refine splitGap ?_ step436690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436691⟩, True.intro⟩, step436692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370533 : Forces 13 101 14 [1,3,0,10,0,6,5,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step414884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414885⟩, True.intro⟩, step414886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291709 : Forces 13 101 13 [1,3,0,10,0,6,5,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370533
  decide +kernel

theorem step291710 : Forces 13 101 13 [1,3,0,10,0,6,5,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step201292 : Forces 13 101 12 [1,3,0,10,0,6,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step291706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291707⟩, True.intro⟩, step291708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291709⟩, step291710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127070 : Forces 13 101 11 [1,3,0,10,0,6,5,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201292
  decide +kernel

theorem step127071 : Forces 13 101 11 [1,3,0,0,10,6,5,8,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step291711 : Forces 13 101 13 [1,3,0,0,0,6,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step291712 : Forces 13 101 13 [1,3,12,0,0,6,5,8,10,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x1929491e58841842082102),(1666,p 0x294a1a2108)] ?_
  decide +kernel

theorem step414888 : Forces 13 101 15 [1,3,0,12,0,6,5,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414889 : Forces 13 101 15 [1,3,14,12,0,6,5,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step436693 : Forces 13 101 16 [1,3,0,12,14,6,5,8,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436694 : Forces 13 101 16 [1,3,15,12,14,6,5,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step436695 : Forces 13 101 16 [1,3,0,12,14,6,5,8,10,15,7,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step414890 : Forces 13 101 15 [1,3,0,12,14,6,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step436693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414891 : Forces 13 101 15 [1,3,0,12,0,6,5,8,10,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step370534 : Forces 13 101 14 [1,3,0,12,0,6,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step414888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414889⟩, True.intro⟩, step414890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291713 : Forces 13 101 13 [1,3,0,12,0,6,5,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370534
  decide +kernel

theorem step291714 : Forces 13 101 13 [1,3,0,0,12,6,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291715 : Forces 13 101 13 [1,3,0,0,0,6,5,8,10,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step201293 : Forces 13 101 12 [1,3,0,0,0,6,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291712⟩, step291713⟩, step291714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127072 : Forces 13 101 11 [1,3,0,0,0,6,5,8,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201293
  decide +kernel

theorem step127073 : Forces 13 101 11 [1,3,0,0,0,6,5,8,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69821 : Forces 13 101 10 [1,3,0,0,0,6,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step127068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127069⟩, step127070⟩, step127071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127072⟩, step127073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32627 : Forces 13 101 9 [1,3,0,0,0,6,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69821
  decide +kernel

theorem step127074 : Forces 13 101 11 [1,3,0,0,0,6,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127075 : Forces 13 101 11 [1,3,10,0,0,6,5,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step291716 : Forces 13 101 13 [1,3,0,10,0,6,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step370535 : Forces 13 101 14 [1,3,12,10,0,6,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step414892 : Forces 13 101 15 [1,3,12,10,13,6,5,0,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414893 : Forces 13 101 15 [1,3,12,10,13,6,5,14,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step414894 : Forces 13 101 15 [1,3,12,10,13,6,5,0,8,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step370536 : Forces 13 101 14 [1,3,12,10,13,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step414892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414893⟩, True.intro⟩, step414894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370537 : Forces 13 101 14 [1,3,12,10,0,6,5,13,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step370538 : Forces 13 101 14 [1,3,12,10,0,6,5,0,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step291717 : Forces 13 101 13 [1,3,12,10,0,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step370535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370536⟩, True.intro⟩, True.intro⟩, step370537⟩, True.intro⟩, step370538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370539 : Forces 13 101 14 [1,3,0,10,12,6,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370540 : Forces 13 101 14 [1,3,13,10,12,6,5,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step370541 : Forces 13 101 14 [1,3,0,10,12,6,5,13,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370542 : Forces 13 101 14 [1,3,0,10,12,6,5,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step291718 : Forces 13 101 13 [1,3,0,10,12,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step370539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370541⟩, True.intro⟩, step370542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370543 : Forces 13 101 14 [1,3,0,10,0,6,5,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370544 : Forces 13 101 14 [1,3,13,10,0,6,5,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370545 : Forces 13 101 14 [1,3,0,10,13,6,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step370546 : Forces 13 101 14 [1,3,0,10,0,6,5,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step291719 : Forces 13 101 13 [1,3,0,10,0,6,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step370543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370544⟩, True.intro⟩, step370545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370547 : Forces 13 101 14 [1,3,0,10,0,6,5,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370548 : Forces 13 101 14 [1,3,13,10,0,6,5,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step370549 : Forces 13 101 14 [1,3,0,10,13,6,5,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step370550 : Forces 13 101 14 [1,3,0,10,0,6,5,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step291720 : Forces 13 101 13 [1,3,0,10,0,6,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step370547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370548⟩, True.intro⟩, step370549⟩, True.intro⟩, True.intro⟩, step370550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201294 : Forces 13 101 12 [1,3,0,10,0,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step291716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291717⟩, True.intro⟩, step291718⟩, True.intro⟩, True.intro⟩, step291719⟩, True.intro⟩, step291720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127076 : Forces 13 101 11 [1,3,0,10,0,6,5,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201294
  decide +kernel

theorem step291721 : Forces 13 101 13 [1,3,0,0,10,6,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step291722 : Forces 13 101 13 [1,3,12,0,10,6,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step370551 : Forces 13 101 14 [1,3,0,12,10,6,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370552 : Forces 13 101 14 [1,3,13,12,10,6,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step370553 : Forces 13 101 14 [1,3,0,12,10,6,5,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step370554 : Forces 13 101 14 [1,3,0,12,10,6,5,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step291723 : Forces 13 101 13 [1,3,0,12,10,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step370551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370553⟩, True.intro⟩, step370554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370555 : Forces 13 101 14 [1,3,0,0,10,6,5,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370556 : Forces 13 101 14 [1,3,13,0,10,6,5,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370557 : Forces 13 101 14 [1,3,0,13,10,6,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step370558 : Forces 13 101 14 [1,3,0,0,10,6,5,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step291724 : Forces 13 101 13 [1,3,0,0,10,6,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step370555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370556⟩, step370557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291725 : Forces 13 101 13 [1,3,0,0,10,6,5,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201295 : Forces 13 101 12 [1,3,0,0,10,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step291721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291722⟩, step291723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291724⟩, True.intro⟩, step291725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127077 : Forces 13 101 11 [1,3,0,0,10,6,5,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201295
  decide +kernel

theorem step291726 : Forces 13 101 13 [1,3,0,0,0,6,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step291727 : Forces 13 101 13 [1,3,12,0,0,6,5,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step370559 : Forces 13 101 14 [1,3,0,12,0,6,5,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370560 : Forces 13 101 14 [1,3,13,12,0,6,5,10,8,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step414895 : Forces 13 101 15 [1,3,0,12,13,6,5,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414896 : Forces 13 101 15 [1,3,14,12,13,6,5,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414897 : Forces 13 101 15 [1,3,0,12,13,6,5,10,8,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step370561 : Forces 13 101 14 [1,3,0,12,13,6,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step414895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370562 : Forces 13 101 14 [1,3,0,12,0,6,5,10,8,13,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step291728 : Forces 13 101 13 [1,3,0,12,0,6,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step370559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370560⟩, True.intro⟩, step370561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291729 : Forces 13 101 13 [1,3,0,0,12,6,5,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291730 : Forces 13 101 13 [1,3,0,0,0,6,5,10,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201296 : Forces 13 101 12 [1,3,0,0,0,6,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step291726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291727⟩, step291728⟩, step291729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127078 : Forces 13 101 11 [1,3,0,0,0,6,5,10,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step201296
  decide +kernel

theorem step291731 : Forces 13 101 13 [1,3,0,0,0,6,5,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step291732 : Forces 13 101 13 [1,3,12,0,0,6,5,0,8,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step370563 : Forces 13 101 14 [1,3,0,12,0,6,5,0,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370564 : Forces 13 101 14 [1,3,13,12,0,6,5,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370565 : Forces 13 101 14 [1,3,0,12,13,6,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step370566 : Forces 13 101 14 [1,3,0,12,0,6,5,13,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step291733 : Forces 13 101 13 [1,3,0,12,0,6,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step370563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370564⟩, True.intro⟩, step370565⟩, True.intro⟩, True.intro⟩, step370566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291734 : Forces 13 101 13 [1,3,0,0,12,6,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step291735 : Forces 13 101 13 [1,3,0,0,0,6,5,12,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201297 : Forces 13 101 12 [1,3,0,0,0,6,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step291731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291732⟩, step291733⟩, step291734⟩, True.intro⟩, True.intro⟩, step291735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127079 : Forces 13 101 11 [1,3,0,0,0,6,5,0,8,10,7,2] [] Required := by
  refine advance 5 7 ?_ step201297
  decide +kernel

theorem step69822 : Forces 13 101 10 [1,3,0,0,0,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step127074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127075⟩, step127076⟩, step127077⟩, True.intro⟩, True.intro⟩, step127078⟩, True.intro⟩, step127079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32628 : Forces 13 101 9 [1,3,0,0,0,6,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69822
  decide +kernel

theorem step127080 : Forces 13 101 11 [1,3,0,0,0,6,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step127081 : Forces 13 101 11 [1,3,10,0,0,6,5,0,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0xaa6420e21061e58841842082102),(1,p 0x55321071a48841842082102),(1,p 0x1321081a2108),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step291736 : Forces 13 101 13 [1,3,0,10,0,6,5,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step291737 : Forces 13 101 13 [1,3,12,10,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370567 : Forces 13 101 14 [1,3,0,10,12,6,5,0,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step370568 : Forces 13 101 14 [1,3,13,10,12,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370569 : Forces 13 101 14 [1,3,0,10,12,6,5,13,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370570 : Forces 13 101 14 [1,3,0,10,12,6,5,0,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step291738 : Forces 13 101 13 [1,3,0,10,12,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step370567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370569⟩, step370570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291739 : Forces 13 101 13 [1,3,0,10,0,6,5,12,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step370571 : Forces 13 101 14 [1,3,0,10,0,6,5,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370572 : Forces 13 101 14 [1,3,13,10,0,6,5,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370573 : Forces 13 101 14 [1,3,0,10,13,6,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step414898 : Forces 13 101 15 [1,3,0,10,0,6,5,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414899 : Forces 13 101 15 [1,3,14,10,0,6,5,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414900 : Forces 13 101 15 [1,3,0,10,14,6,5,13,12,8,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step370574 : Forces 13 101 14 [1,3,0,10,0,6,5,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step414898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414899⟩, True.intro⟩, step414900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291740 : Forces 13 101 13 [1,3,0,10,0,6,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step370571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370572⟩, True.intro⟩, step370573⟩, True.intro⟩, True.intro⟩, step370574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201298 : Forces 13 101 12 [1,3,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step291736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291737⟩, True.intro⟩, step291738⟩, True.intro⟩, True.intro⟩, step291739⟩, step291740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127082 : Forces 13 101 11 [1,3,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step201298
  decide +kernel

theorem step291741 : Forces 13 101 13 [1,3,0,0,10,6,5,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step291742 : Forces 13 101 13 [1,3,12,0,10,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370575 : Forces 13 101 14 [1,3,0,12,10,6,5,0,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step370576 : Forces 13 101 14 [1,3,13,12,10,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370577 : Forces 13 101 14 [1,3,0,12,10,6,5,13,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step370578 : Forces 13 101 14 [1,3,0,12,10,6,5,0,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step291743 : Forces 13 101 13 [1,3,0,12,10,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step370575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370577⟩, step370578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291744 : Forces 13 101 13 [1,3,0,0,10,6,5,12,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step370579 : Forces 13 101 14 [1,3,0,0,10,6,5,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step370580 : Forces 13 101 14 [1,3,13,0,10,6,5,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370581 : Forces 13 101 14 [1,3,0,13,10,6,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step370582 : Forces 13 101 14 [1,3,0,0,10,6,5,13,12,8,7,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step291745 : Forces 13 101 13 [1,3,0,0,10,6,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step370579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370580⟩, step370581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201299 : Forces 13 101 12 [1,3,0,0,10,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step291741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291742⟩, step291743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291744⟩, step291745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127083 : Forces 13 101 11 [1,3,0,0,10,6,5,0,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step201299
  decide +kernel

theorem step127084 : Forces 13 101 11 [1,3,0,0,0,6,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step291746 : Forces 13 101 13 [1,3,0,0,0,6,5,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step291747 : Forces 13 101 13 [1,3,12,0,0,6,5,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370583 : Forces 13 101 14 [1,3,0,12,0,6,5,0,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370584 : Forces 13 101 14 [1,3,13,12,0,6,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370585 : Forces 13 101 14 [1,3,0,12,13,6,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step370586 : Forces 13 101 14 [1,3,0,12,0,6,5,13,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step291748 : Forces 13 101 13 [1,3,0,12,0,6,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step370583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370584⟩, True.intro⟩, step370585⟩, True.intro⟩, True.intro⟩, step370586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291749 : Forces 13 101 13 [1,3,0,0,12,6,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step291750 : Forces 13 101 13 [1,3,0,0,0,6,5,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201300 : Forces 13 101 12 [1,3,0,0,0,6,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step291746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291747⟩, step291748⟩, step291749⟩, True.intro⟩, True.intro⟩, step291750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127085 : Forces 13 101 11 [1,3,0,0,0,6,5,0,10,8,7,2] [] Required := by
  refine advance 5 7 ?_ step201300
  decide +kernel

theorem step69823 : Forces 13 101 10 [1,3,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step127080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127081⟩, step127082⟩, step127083⟩, True.intro⟩, True.intro⟩, step127084⟩, step127085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32629 : Forces 13 101 9 [1,3,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69823
  decide +kernel

theorem step14538 : Forces 13 101 8 [1,3,0,0,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step32623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32624⟩, step32625⟩, step32626⟩, True.intro⟩, True.intro⟩, step32627⟩, step32628⟩, step32629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14539 : Forces 13 101 8 [1,3,0,0,0,0,5,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step14540 : Forces 13 101 8 [1,3,7,0,0,0,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

end Pure13L101
