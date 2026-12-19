import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69380 : Forces 13 101 10 [1,3,0,0,0,5,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step69381 : Forces 13 101 10 [1,3,9,0,0,5,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126362 : Forces 13 101 11 [1,3,0,9,0,5,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126363 : Forces 13 101 11 [1,3,10,9,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x32aa6420e21061e3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step200400 : Forces 13 101 12 [1,3,0,9,10,5,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200401 : Forces 13 101 12 [1,3,11,9,10,5,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step369816 : Forces 13 101 14 [1,3,0,9,10,5,7,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369817 : Forces 13 101 14 [1,3,13,9,10,5,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step369818 : Forces 13 101 14 [1,3,0,9,10,5,7,11,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step369819 : Forces 13 101 14 [1,3,0,9,10,5,7,11,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290571 : Forces 13 101 13 [1,3,0,9,10,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step369816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369818⟩, step369819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200402 : Forces 13 101 12 [1,3,0,9,10,5,7,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290571
  decide +kernel

theorem step369820 : Forces 13 101 14 [1,3,0,9,10,5,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369821 : Forces 13 101 14 [1,3,13,9,10,5,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step369822 : Forces 13 101 14 [1,3,0,9,10,5,7,13,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step369823 : Forces 13 101 14 [1,3,0,9,10,5,7,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290572 : Forces 13 101 13 [1,3,0,9,10,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step369820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369822⟩, True.intro⟩, step369823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200403 : Forces 13 101 12 [1,3,0,9,10,5,7,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290572
  decide +kernel

theorem step200404 : Forces 13 101 12 [1,3,0,9,10,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126364 : Forces 13 101 11 [1,3,0,9,10,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200402⟩, step200403⟩, step200404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200405 : Forces 13 101 12 [1,3,0,9,0,5,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200406 : Forces 13 101 12 [1,3,11,9,0,5,7,10,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step369824 : Forces 13 101 14 [1,3,0,9,11,5,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369825 : Forces 13 101 14 [1,3,13,9,11,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step369826 : Forces 13 101 14 [1,3,0,9,11,5,7,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step414488 : Forces 13 101 15 [1,3,0,9,11,5,7,10,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414489 : Forces 13 101 15 [1,3,14,9,11,5,7,10,0,13,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step414490 : Forces 13 101 15 [1,3,0,9,11,5,7,10,14,13,6,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step369827 : Forces 13 101 14 [1,3,0,9,11,5,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step414488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290573 : Forces 13 101 13 [1,3,0,9,11,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step369824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369826⟩, step369827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200407 : Forces 13 101 12 [1,3,0,9,11,5,7,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290573
  decide +kernel

theorem step369828 : Forces 13 101 14 [1,3,0,9,0,5,7,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369829 : Forces 13 101 14 [1,3,13,9,0,5,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step369830 : Forces 13 101 14 [1,3,0,9,13,5,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step369831 : Forces 13 101 14 [1,3,0,9,0,5,7,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290574 : Forces 13 101 13 [1,3,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step369828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369829⟩, True.intro⟩, step369830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200408 : Forces 13 101 12 [1,3,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290574
  decide +kernel

theorem step200409 : Forces 13 101 12 [1,3,0,9,0,5,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step126365 : Forces 13 101 11 [1,3,0,9,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200406⟩, True.intro⟩, step200407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200408⟩, step200409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200410 : Forces 13 101 12 [1,3,0,9,0,5,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369832 : Forces 13 101 14 [1,3,11,9,0,5,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369833 : Forces 13 101 14 [1,3,11,9,13,5,7,0,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c841c420c)] ?_
  decide +kernel

theorem step369834 : Forces 13 101 14 [1,3,11,9,0,5,7,13,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step369835 : Forces 13 101 14 [1,3,11,9,0,5,7,0,10,13,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step290575 : Forces 13 101 13 [1,3,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step369832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369833⟩, True.intro⟩, True.intro⟩, step369834⟩, True.intro⟩, step369835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200411 : Forces 13 101 12 [1,3,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290575
  decide +kernel

theorem step369836 : Forces 13 101 14 [1,3,0,9,11,5,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369837 : Forces 13 101 14 [1,3,13,9,11,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step369838 : Forces 13 101 14 [1,3,0,9,11,5,7,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step369839 : Forces 13 101 14 [1,3,0,9,11,5,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step290576 : Forces 13 101 13 [1,3,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step369836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369838⟩, True.intro⟩, step369839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200412 : Forces 13 101 12 [1,3,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290576
  decide +kernel

theorem step369840 : Forces 13 101 14 [1,3,0,9,0,5,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414491 : Forces 13 101 15 [1,3,13,9,0,5,7,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step414492 : Forces 13 101 15 [1,3,13,9,14,5,7,11,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step414493 : Forces 13 101 15 [1,3,13,9,0,5,7,11,10,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step369841 : Forces 13 101 14 [1,3,13,9,0,5,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step414491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369842 : Forces 13 101 14 [1,3,0,9,13,5,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369843 : Forces 13 101 14 [1,3,0,9,0,5,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step290577 : Forces 13 101 13 [1,3,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step369840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369841⟩, True.intro⟩, step369842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200413 : Forces 13 101 12 [1,3,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290577
  decide +kernel

theorem step369844 : Forces 13 101 14 [1,3,0,9,0,5,7,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369845 : Forces 13 101 14 [1,3,13,9,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369846 : Forces 13 101 14 [1,3,0,9,13,5,7,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step414494 : Forces 13 101 15 [1,3,0,9,0,5,7,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414495 : Forces 13 101 15 [1,3,14,9,0,5,7,13,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414496 : Forces 13 101 15 [1,3,0,9,14,5,7,13,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step369847 : Forces 13 101 14 [1,3,0,9,0,5,7,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step414494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414495⟩, True.intro⟩, step414496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290578 : Forces 13 101 13 [1,3,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step369844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369845⟩, True.intro⟩, step369846⟩, True.intro⟩, True.intro⟩, step369847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200414 : Forces 13 101 12 [1,3,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step290578
  decide +kernel

theorem step126366 : Forces 13 101 11 [1,3,0,9,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200411⟩, True.intro⟩, step200412⟩, True.intro⟩, True.intro⟩, step200413⟩, True.intro⟩, step200414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200415 : Forces 13 101 12 [1,3,0,9,0,5,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200416 : Forces 13 101 12 [1,3,11,9,0,5,7,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step200417 : Forces 13 101 12 [1,3,0,9,11,5,7,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200418 : Forces 13 101 12 [1,3,0,9,0,5,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step369848 : Forces 13 101 14 [1,3,0,9,0,5,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369849 : Forces 13 101 14 [1,3,13,9,0,5,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369850 : Forces 13 101 14 [1,3,0,9,13,5,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step414497 : Forces 13 101 15 [1,3,0,9,0,5,7,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414498 : Forces 13 101 15 [1,3,14,9,0,5,7,13,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step436539 : Forces 13 101 16 [1,3,0,9,14,5,7,13,11,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436540 : Forces 13 101 16 [1,3,15,9,14,5,7,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step414499 : Forces 13 101 15 [1,3,0,9,14,5,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step436539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369851 : Forces 13 101 14 [1,3,0,9,0,5,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step414497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414498⟩, True.intro⟩, step414499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290579 : Forces 13 101 13 [1,3,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step369848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369849⟩, True.intro⟩, step369850⟩, True.intro⟩, True.intro⟩, step369851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200419 : Forces 13 101 12 [1,3,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step290579
  decide +kernel

theorem step126367 : Forces 13 101 11 [1,3,0,9,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step200415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200416⟩, True.intro⟩, step200417⟩, True.intro⟩, True.intro⟩, step200418⟩, step200419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69382 : Forces 13 101 10 [1,3,0,9,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126363⟩, True.intro⟩, step126364⟩, True.intro⟩, True.intro⟩, step126365⟩, step126366⟩, step126367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126368 : Forces 13 101 11 [1,3,0,0,9,5,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step126369 : Forces 13 101 11 [1,3,10,0,9,5,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step200420 : Forces 13 101 12 [1,3,0,10,9,5,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200421 : Forces 13 101 12 [1,3,11,10,9,5,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step369852 : Forces 13 101 14 [1,3,0,10,9,5,7,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369853 : Forces 13 101 14 [1,3,13,10,9,5,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step369854 : Forces 13 101 14 [1,3,0,10,9,5,7,11,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step369855 : Forces 13 101 14 [1,3,0,10,9,5,7,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290580 : Forces 13 101 13 [1,3,0,10,9,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step369852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369854⟩, step369855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200422 : Forces 13 101 12 [1,3,0,10,9,5,7,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290580
  decide +kernel

theorem step369856 : Forces 13 101 14 [1,3,0,10,9,5,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369857 : Forces 13 101 14 [1,3,13,10,9,5,7,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step369858 : Forces 13 101 14 [1,3,0,10,9,5,7,13,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step369859 : Forces 13 101 14 [1,3,0,10,9,5,7,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290581 : Forces 13 101 13 [1,3,0,10,9,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step369856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369858⟩, True.intro⟩, step369859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200423 : Forces 13 101 12 [1,3,0,10,9,5,7,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290581
  decide +kernel

theorem step200424 : Forces 13 101 12 [1,3,0,10,9,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126370 : Forces 13 101 11 [1,3,0,10,9,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step200420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200422⟩, step200423⟩, step200424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200425 : Forces 13 101 12 [1,3,0,0,9,5,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200426 : Forces 13 101 12 [1,3,11,0,9,5,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step369860 : Forces 13 101 14 [1,3,0,11,9,5,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369861 : Forces 13 101 14 [1,3,13,11,9,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step436541 : Forces 13 101 16 [1,3,0,11,9,5,7,10,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436542 : Forces 13 101 16 [1,3,15,11,9,5,7,10,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step436543 : Forces 13 101 16 [1,3,0,11,9,5,7,10,13,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step414500 : Forces 13 101 15 [1,3,0,11,9,5,7,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step436541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369862 : Forces 13 101 14 [1,3,0,11,9,5,7,10,13,0,6,2] [] Required := by
  refine advance 4 6 ?_ step414500
  decide +kernel

theorem step369863 : Forces 13 101 14 [1,3,0,11,9,5,7,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290582 : Forces 13 101 13 [1,3,0,11,9,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step369860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369862⟩, step369863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200427 : Forces 13 101 12 [1,3,0,11,9,5,7,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290582
  decide +kernel

theorem step200428 : Forces 13 101 12 [1,3,0,0,9,5,7,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200429 : Forces 13 101 12 [1,3,0,0,9,5,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step126371 : Forces 13 101 11 [1,3,0,0,9,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step200425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200426⟩, step200427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200428⟩, step200429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200430 : Forces 13 101 12 [1,3,0,0,9,5,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200431 : Forces 13 101 12 [1,3,11,0,9,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step369864 : Forces 13 101 14 [1,3,0,11,9,5,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step436544 : Forces 13 101 16 [1,3,13,11,9,5,7,0,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436545 : Forces 13 101 16 [1,3,13,11,9,5,7,15,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step436546 : Forces 13 101 16 [1,3,13,11,9,5,7,0,10,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step414501 : Forces 13 101 15 [1,3,13,11,9,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step436544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436545⟩, True.intro⟩, step436546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369865 : Forces 13 101 14 [1,3,13,11,9,5,7,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step414501
  decide +kernel

theorem step369866 : Forces 13 101 14 [1,3,0,11,9,5,7,13,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369867 : Forces 13 101 14 [1,3,0,11,9,5,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step290583 : Forces 13 101 13 [1,3,0,11,9,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step369864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369866⟩, True.intro⟩, step369867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200432 : Forces 13 101 12 [1,3,0,11,9,5,7,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290583
  decide +kernel

theorem step200433 : Forces 13 101 12 [1,3,0,0,9,5,7,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200434 : Forces 13 101 12 [1,3,0,0,9,5,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step126372 : Forces 13 101 11 [1,3,0,0,9,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step200430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200431⟩, step200432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200433⟩, True.intro⟩, step200434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200435 : Forces 13 101 12 [1,3,0,0,9,5,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step200436 : Forces 13 101 12 [1,3,11,0,9,5,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step369868 : Forces 13 101 14 [1,3,0,11,9,5,7,0,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step369869 : Forces 13 101 14 [1,3,13,11,9,5,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369870 : Forces 13 101 14 [1,3,0,11,9,5,7,13,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step436547 : Forces 13 101 16 [1,3,0,11,9,5,7,0,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436548 : Forces 13 101 16 [1,3,15,11,9,5,7,0,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step449644 : Forces 13 101 18 [1,3,0,11,9,5,7,15,13,10,6,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449645 : Forces 13 101 18 [1,3,17,11,9,5,7,15,13,10,6,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step445976 : Forces 13 101 17 [1,3,0,11,9,5,7,15,13,10,6,2] [] Required := by
  refine splitGap ?_ step449644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436549 : Forces 13 101 16 [1,3,0,11,9,5,7,15,13,10,6,2] [] Required := by
  refine advance 9 11 ?_ step445976
  decide +kernel

theorem step414502 : Forces 13 101 15 [1,3,0,11,9,5,7,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step436547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369871 : Forces 13 101 14 [1,3,0,11,9,5,7,0,13,10,6,2] [] Required := by
  refine advance 4 6 ?_ step414502
  decide +kernel

theorem step290584 : Forces 13 101 13 [1,3,0,11,9,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step369868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369870⟩, step369871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200437 : Forces 13 101 12 [1,3,0,11,9,5,7,0,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step290584
  decide +kernel

theorem step200438 : Forces 13 101 12 [1,3,0,0,9,5,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200439 : Forces 13 101 12 [1,3,0,0,9,5,7,0,11,10,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step126373 : Forces 13 101 11 [1,3,0,0,9,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step200435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200436⟩, step200437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200438⟩, step200439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69383 : Forces 13 101 10 [1,3,0,0,9,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step126368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126369⟩, step126370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126371⟩, step126372⟩, step126373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126374 : Forces 13 101 11 [1,3,0,0,0,5,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step126375 : Forces 13 101 11 [1,3,10,0,0,5,7,9,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x172529162108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step200440 : Forces 13 101 12 [1,3,0,10,0,5,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200441 : Forces 13 101 12 [1,3,11,10,0,5,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step200442 : Forces 13 101 12 [1,3,0,10,11,5,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step369872 : Forces 13 101 14 [1,3,0,10,0,5,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369873 : Forces 13 101 14 [1,3,13,10,0,5,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step414503 : Forces 13 101 15 [1,3,0,10,13,5,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414504 : Forces 13 101 15 [1,3,14,10,13,5,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step414505 : Forces 13 101 15 [1,3,0,10,13,5,7,9,11,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step369874 : Forces 13 101 14 [1,3,0,10,13,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step414503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369875 : Forces 13 101 14 [1,3,0,10,0,5,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step290585 : Forces 13 101 13 [1,3,0,10,0,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step369872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369873⟩, True.intro⟩, step369874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200443 : Forces 13 101 12 [1,3,0,10,0,5,7,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290585
  decide +kernel

theorem step369876 : Forces 13 101 14 [1,3,0,10,0,5,7,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369877 : Forces 13 101 14 [1,3,13,10,0,5,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414506 : Forces 13 101 15 [1,3,0,10,13,5,7,9,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414507 : Forces 13 101 15 [1,3,14,10,13,5,7,9,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414508 : Forces 13 101 15 [1,3,0,10,13,5,7,9,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step369878 : Forces 13 101 14 [1,3,0,10,13,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step414506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414509 : Forces 13 101 15 [1,3,0,10,0,5,7,9,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414510 : Forces 13 101 15 [1,3,14,10,0,5,7,9,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414511 : Forces 13 101 15 [1,3,0,10,14,5,7,9,13,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step369879 : Forces 13 101 14 [1,3,0,10,0,5,7,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step414509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414510⟩, True.intro⟩, step414511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290586 : Forces 13 101 13 [1,3,0,10,0,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step369876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369877⟩, True.intro⟩, step369878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200444 : Forces 13 101 12 [1,3,0,10,0,5,7,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step290586
  decide +kernel

theorem step126376 : Forces 13 101 11 [1,3,0,10,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200441⟩, True.intro⟩, step200442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200443⟩, step200444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200445 : Forces 13 101 12 [1,3,0,0,10,5,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200446 : Forces 13 101 12 [1,3,11,0,10,5,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step200447 : Forces 13 101 12 [1,3,0,11,10,5,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step369880 : Forces 13 101 14 [1,3,0,0,10,5,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369881 : Forces 13 101 14 [1,3,13,0,10,5,7,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step414512 : Forces 13 101 15 [1,3,0,13,10,5,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414513 : Forces 13 101 15 [1,3,14,13,10,5,7,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step414514 : Forces 13 101 15 [1,3,0,13,10,5,7,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369882 : Forces 13 101 14 [1,3,0,13,10,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step414512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369883 : Forces 13 101 14 [1,3,0,0,10,5,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step290587 : Forces 13 101 13 [1,3,0,0,10,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step369880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369881⟩, step369882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200448 : Forces 13 101 12 [1,3,0,0,10,5,7,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290587
  decide +kernel

theorem step200449 : Forces 13 101 12 [1,3,0,0,10,5,7,9,0,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step126377 : Forces 13 101 11 [1,3,0,0,10,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step200445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200446⟩, step200447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200448⟩, step200449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200450 : Forces 13 101 12 [1,3,0,0,0,5,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200451 : Forces 13 101 12 [1,3,11,0,0,5,7,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step369884 : Forces 13 101 14 [1,3,0,11,0,5,7,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369885 : Forces 13 101 14 [1,3,13,11,0,5,7,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step414515 : Forces 13 101 15 [1,3,0,11,13,5,7,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414516 : Forces 13 101 15 [1,3,14,11,13,5,7,9,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step414517 : Forces 13 101 15 [1,3,0,11,13,5,7,9,10,14,6,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step369886 : Forces 13 101 14 [1,3,0,11,13,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step414515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369887 : Forces 13 101 14 [1,3,0,11,0,5,7,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step290588 : Forces 13 101 13 [1,3,0,11,0,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step369884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369885⟩, True.intro⟩, step369886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200452 : Forces 13 101 12 [1,3,0,11,0,5,7,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290588
  decide +kernel

theorem step200453 : Forces 13 101 12 [1,3,0,0,11,5,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step200454 : Forces 13 101 12 [1,3,0,0,0,5,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126378 : Forces 13 101 11 [1,3,0,0,0,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step200450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200451⟩, step200452⟩, step200453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126379 : Forces 13 101 11 [1,3,0,0,0,5,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step69384 : Forces 13 101 10 [1,3,0,0,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step126374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126375⟩, step126376⟩, step126377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126378⟩, step126379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126380 : Forces 13 101 11 [1,3,0,0,0,5,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step126381 : Forces 13 101 11 [1,3,10,0,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step200455 : Forces 13 101 12 [1,3,0,10,0,5,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369888 : Forces 13 101 14 [1,3,11,10,0,5,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369889 : Forces 13 101 14 [1,3,11,10,13,5,7,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step369890 : Forces 13 101 14 [1,3,11,10,0,5,7,13,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step369891 : Forces 13 101 14 [1,3,11,10,0,5,7,0,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step290589 : Forces 13 101 13 [1,3,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step369888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369889⟩, True.intro⟩, True.intro⟩, step369890⟩, True.intro⟩, step369891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200456 : Forces 13 101 12 [1,3,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290589
  decide +kernel

theorem step369892 : Forces 13 101 14 [1,3,0,10,11,5,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369893 : Forces 13 101 14 [1,3,13,10,11,5,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step414518 : Forces 13 101 15 [1,3,0,10,11,5,7,13,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436550 : Forces 13 101 16 [1,3,14,10,11,5,7,13,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step436551 : Forces 13 101 16 [1,3,14,10,11,5,7,13,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step414519 : Forces 13 101 15 [1,3,14,10,11,5,7,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step436550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414520 : Forces 13 101 15 [1,3,0,10,11,5,7,13,9,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step369894 : Forces 13 101 14 [1,3,0,10,11,5,7,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step414518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369895 : Forces 13 101 14 [1,3,0,10,11,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290590 : Forces 13 101 13 [1,3,0,10,11,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step369892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369894⟩, True.intro⟩, step369895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200457 : Forces 13 101 12 [1,3,0,10,11,5,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290590
  decide +kernel

theorem step369896 : Forces 13 101 14 [1,3,0,10,0,5,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369897 : Forces 13 101 14 [1,3,13,10,0,5,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step369898 : Forces 13 101 14 [1,3,0,10,13,5,7,11,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414521 : Forces 13 101 15 [1,3,0,10,0,5,7,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414522 : Forces 13 101 15 [1,3,14,10,0,5,7,11,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step414523 : Forces 13 101 15 [1,3,0,10,14,5,7,11,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step369899 : Forces 13 101 14 [1,3,0,10,0,5,7,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step414521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414522⟩, True.intro⟩, step414523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290591 : Forces 13 101 13 [1,3,0,10,0,5,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step369896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369897⟩, True.intro⟩, step369898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200458 : Forces 13 101 12 [1,3,0,10,0,5,7,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290591
  decide +kernel

theorem step369900 : Forces 13 101 14 [1,3,0,10,0,5,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369901 : Forces 13 101 14 [1,3,13,10,0,5,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369902 : Forces 13 101 14 [1,3,0,10,13,5,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step369903 : Forces 13 101 14 [1,3,0,10,0,5,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step290592 : Forces 13 101 13 [1,3,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step369900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369901⟩, True.intro⟩, step369902⟩, True.intro⟩, True.intro⟩, step369903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200459 : Forces 13 101 12 [1,3,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step290592
  decide +kernel

theorem step126382 : Forces 13 101 11 [1,3,0,10,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200456⟩, True.intro⟩, step200457⟩, True.intro⟩, True.intro⟩, step200458⟩, True.intro⟩, step200459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200460 : Forces 13 101 12 [1,3,0,0,10,5,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200461 : Forces 13 101 12 [1,3,11,0,10,5,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step369904 : Forces 13 101 14 [1,3,0,11,10,5,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414524 : Forces 13 101 15 [1,3,13,11,10,5,7,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414525 : Forces 13 101 15 [1,3,13,11,10,5,7,14,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step414526 : Forces 13 101 15 [1,3,13,11,10,5,7,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369905 : Forces 13 101 14 [1,3,13,11,10,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step414524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414525⟩, True.intro⟩, step414526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369906 : Forces 13 101 14 [1,3,0,11,10,5,7,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step369907 : Forces 13 101 14 [1,3,0,11,10,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290593 : Forces 13 101 13 [1,3,0,11,10,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step369904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369906⟩, True.intro⟩, step369907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200462 : Forces 13 101 12 [1,3,0,11,10,5,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290593
  decide +kernel

theorem step369908 : Forces 13 101 14 [1,3,0,0,10,5,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414527 : Forces 13 101 15 [1,3,13,0,10,5,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414528 : Forces 13 101 15 [1,3,13,14,10,5,7,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step414529 : Forces 13 101 15 [1,3,13,0,10,5,7,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step369909 : Forces 13 101 14 [1,3,13,0,10,5,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step414527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369910 : Forces 13 101 14 [1,3,0,13,10,5,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step369911 : Forces 13 101 14 [1,3,0,0,10,5,7,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step290594 : Forces 13 101 13 [1,3,0,0,10,5,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step369908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369909⟩, step369910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200463 : Forces 13 101 12 [1,3,0,0,10,5,7,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290594
  decide +kernel

theorem step369912 : Forces 13 101 14 [1,3,0,0,10,5,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step369913 : Forces 13 101 14 [1,3,13,0,10,5,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369914 : Forces 13 101 14 [1,3,0,13,10,5,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step369915 : Forces 13 101 14 [1,3,0,0,10,5,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step290595 : Forces 13 101 13 [1,3,0,0,10,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step369912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369913⟩, step369914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200464 : Forces 13 101 12 [1,3,0,0,10,5,7,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step290595
  decide +kernel

theorem step126383 : Forces 13 101 11 [1,3,0,0,10,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step200460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200461⟩, step200462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200463⟩, True.intro⟩, step200464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200465 : Forces 13 101 12 [1,3,0,0,0,5,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200466 : Forces 13 101 12 [1,3,11,0,0,5,7,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step369916 : Forces 13 101 14 [1,3,0,11,0,5,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369917 : Forces 13 101 14 [1,3,13,11,0,5,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step414530 : Forces 13 101 15 [1,3,0,11,13,5,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414531 : Forces 13 101 15 [1,3,14,11,13,5,7,10,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step414532 : Forces 13 101 15 [1,3,0,11,13,5,7,10,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step369918 : Forces 13 101 14 [1,3,0,11,13,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step414530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369919 : Forces 13 101 14 [1,3,0,11,0,5,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290596 : Forces 13 101 13 [1,3,0,11,0,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369917⟩, True.intro⟩, step369918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200467 : Forces 13 101 12 [1,3,0,11,0,5,7,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290596
  decide +kernel

theorem step369920 : Forces 13 101 14 [1,3,0,0,11,5,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369921 : Forces 13 101 14 [1,3,13,0,11,5,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step414533 : Forces 13 101 15 [1,3,0,13,11,5,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414534 : Forces 13 101 15 [1,3,14,13,11,5,7,10,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step414535 : Forces 13 101 15 [1,3,0,13,11,5,7,10,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step369922 : Forces 13 101 14 [1,3,0,13,11,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step414533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369923 : Forces 13 101 14 [1,3,0,0,11,5,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290597 : Forces 13 101 13 [1,3,0,0,11,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step369920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369921⟩, step369922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200468 : Forces 13 101 12 [1,3,0,0,11,5,7,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step290597
  decide +kernel

theorem step200469 : Forces 13 101 12 [1,3,0,0,0,5,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126384 : Forces 13 101 11 [1,3,0,0,0,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step200465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200466⟩, step200467⟩, step200468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200470 : Forces 13 101 12 [1,3,0,0,0,5,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200471 : Forces 13 101 12 [1,3,11,0,0,5,7,0,9,10,6,2] [] Required := by
  refine priced 10000 [(385,p 0x2a4a0e25061e68841842082102),(769,p 0x264a0e21061e68841842082102),(384,p 0x264a0e21061e48841842082102),(1539,p 0x21081a2108)] ?_
  decide +kernel

theorem step369924 : Forces 13 101 14 [1,3,0,11,0,5,7,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369925 : Forces 13 101 14 [1,3,13,11,0,5,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369926 : Forces 13 101 14 [1,3,0,11,13,5,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step369927 : Forces 13 101 14 [1,3,0,11,0,5,7,13,9,10,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step290598 : Forces 13 101 13 [1,3,0,11,0,5,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step369924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369925⟩, True.intro⟩, step369926⟩, True.intro⟩, True.intro⟩, step369927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200472 : Forces 13 101 12 [1,3,0,11,0,5,7,0,9,10,6,2] [] Required := by
  refine advance 5 7 ?_ step290598
  decide +kernel

theorem step200473 : Forces 13 101 12 [1,3,0,0,11,5,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200474 : Forces 13 101 12 [1,3,0,0,0,5,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step126385 : Forces 13 101 11 [1,3,0,0,0,5,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step200470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200471⟩, step200472⟩, step200473⟩, True.intro⟩, True.intro⟩, step200474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69385 : Forces 13 101 10 [1,3,0,0,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step126380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126381⟩, step126382⟩, step126383⟩, True.intro⟩, True.intro⟩, step126384⟩, True.intro⟩, step126385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126386 : Forces 13 101 11 [1,3,0,0,0,5,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step126387 : Forces 13 101 11 [1,3,10,0,0,5,7,0,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xaa6420e21061e58841842082102),(1,p 0x55321071a48841842082102),(1,p 0x1321081a2108),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step200475 : Forces 13 101 12 [1,3,0,10,0,5,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200476 : Forces 13 101 12 [1,3,11,10,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step369928 : Forces 13 101 14 [1,3,0,10,11,5,7,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step369929 : Forces 13 101 14 [1,3,13,10,11,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414536 : Forces 13 101 15 [1,3,0,10,11,5,7,13,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414537 : Forces 13 101 15 [1,3,14,10,11,5,7,13,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414538 : Forces 13 101 15 [1,3,0,10,11,5,7,13,14,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step369930 : Forces 13 101 14 [1,3,0,10,11,5,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step414536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414539 : Forces 13 101 15 [1,3,0,10,11,5,7,0,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414540 : Forces 13 101 15 [1,3,14,10,11,5,7,0,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414541 : Forces 13 101 15 [1,3,0,10,11,5,7,14,13,9,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step369931 : Forces 13 101 14 [1,3,0,10,11,5,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step414539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290599 : Forces 13 101 13 [1,3,0,10,11,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step369928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369930⟩, step369931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200477 : Forces 13 101 12 [1,3,0,10,11,5,7,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290599
  decide +kernel

theorem step369932 : Forces 13 101 14 [1,3,0,10,0,5,7,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369933 : Forces 13 101 14 [1,3,13,10,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369934 : Forces 13 101 14 [1,3,0,10,13,5,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414542 : Forces 13 101 15 [1,3,0,10,0,5,7,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414543 : Forces 13 101 15 [1,3,14,10,0,5,7,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414544 : Forces 13 101 15 [1,3,0,10,14,5,7,11,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step369935 : Forces 13 101 14 [1,3,0,10,0,5,7,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step414542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414543⟩, True.intro⟩, step414544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290600 : Forces 13 101 13 [1,3,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step369932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369933⟩, True.intro⟩, step369934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200478 : Forces 13 101 12 [1,3,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290600
  decide +kernel

theorem step369936 : Forces 13 101 14 [1,3,0,10,0,5,7,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369937 : Forces 13 101 14 [1,3,13,10,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369938 : Forces 13 101 14 [1,3,0,10,13,5,7,0,11,9,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step369939 : Forces 13 101 14 [1,3,0,10,0,5,7,13,11,9,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step290601 : Forces 13 101 13 [1,3,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step369936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369937⟩, True.intro⟩, step369938⟩, True.intro⟩, True.intro⟩, step369939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200479 : Forces 13 101 12 [1,3,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290601
  decide +kernel

theorem step126388 : Forces 13 101 11 [1,3,0,10,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step200475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200476⟩, True.intro⟩, step200477⟩, True.intro⟩, True.intro⟩, step200478⟩, step200479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126389 : Forces 13 101 11 [1,3,0,0,10,5,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126390 : Forces 13 101 11 [1,3,0,0,0,5,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step200480 : Forces 13 101 12 [1,3,0,0,0,5,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200481 : Forces 13 101 12 [1,3,11,0,0,5,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step369940 : Forces 13 101 14 [1,3,0,11,0,5,7,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369941 : Forces 13 101 14 [1,3,13,11,0,5,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369942 : Forces 13 101 14 [1,3,0,11,13,5,7,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369943 : Forces 13 101 14 [1,3,0,11,0,5,7,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step290602 : Forces 13 101 13 [1,3,0,11,0,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step369940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369941⟩, True.intro⟩, step369942⟩, True.intro⟩, True.intro⟩, step369943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200482 : Forces 13 101 12 [1,3,0,11,0,5,7,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290602
  decide +kernel

theorem step369944 : Forces 13 101 14 [1,3,0,0,11,5,7,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step369945 : Forces 13 101 14 [1,3,13,0,11,5,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414545 : Forces 13 101 15 [1,3,0,13,11,5,7,0,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414546 : Forces 13 101 15 [1,3,14,13,11,5,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414547 : Forces 13 101 15 [1,3,0,13,11,5,7,14,10,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step369946 : Forces 13 101 14 [1,3,0,13,11,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step414545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369947 : Forces 13 101 14 [1,3,0,0,11,5,7,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step290603 : Forces 13 101 13 [1,3,0,0,11,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step369944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369945⟩, step369946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200483 : Forces 13 101 12 [1,3,0,0,11,5,7,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290603
  decide +kernel

theorem step369948 : Forces 13 101 14 [1,3,0,0,0,5,7,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step369949 : Forces 13 101 14 [1,3,13,0,0,5,7,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414548 : Forces 13 101 15 [1,3,0,13,0,5,7,11,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414549 : Forces 13 101 15 [1,3,14,13,0,5,7,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414550 : Forces 13 101 15 [1,3,0,13,14,5,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 8 12 27 ?_
  decide +kernel

theorem step369950 : Forces 13 101 14 [1,3,0,13,0,5,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step414548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414549⟩, True.intro⟩, step414550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369951 : Forces 13 101 14 [1,3,0,0,13,5,7,11,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step290604 : Forces 13 101 13 [1,3,0,0,0,5,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step369948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369949⟩, step369950⟩, step369951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200484 : Forces 13 101 12 [1,3,0,0,0,5,7,11,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step290604
  decide +kernel

theorem step126391 : Forces 13 101 11 [1,3,0,0,0,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step200480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200481⟩, step200482⟩, step200483⟩, True.intro⟩, True.intro⟩, step200484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69386 : Forces 13 101 10 [1,3,0,0,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step126386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126387⟩, step126388⟩, step126389⟩, True.intro⟩, True.intro⟩, step126390⟩, step126391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32472 : Forces 13 101 9 [1,3,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step69380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69381⟩, step69382⟩, step69383⟩, True.intro⟩, True.intro⟩, step69384⟩, step69385⟩, step69386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14503 : Forces 13 101 8 [1,3,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32472
  decide +kernel

end Pure13L101
