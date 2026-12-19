import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58379 : Forces 13 101 10 [1,5,0,0,0,2,8,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step58380 : Forces 13 101 10 [1,5,9,0,0,2,8,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step177798 : Forces 13 101 12 [1,5,0,9,0,2,8,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177799 : Forces 13 101 12 [1,5,11,9,0,2,8,0,0,0,4,3] [] Required := by
  refine priced 5 [(1,p 0x32ba6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step265734 : Forces 13 101 13 [1,5,0,9,11,2,8,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step265735 : Forces 13 101 13 [1,5,12,9,11,2,8,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step265736 : Forces 13 101 13 [1,5,0,9,11,2,8,12,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step407121 : Forces 13 101 15 [1,5,0,9,11,2,8,0,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407122 : Forces 13 101 15 [1,5,14,9,11,2,8,0,12,0,4,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step407123 : Forces 13 101 15 [1,5,0,9,11,2,8,14,12,0,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step407124 : Forces 13 101 15 [1,5,0,9,11,2,8,0,12,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355481 : Forces 13 101 14 [1,5,0,9,11,2,8,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step407121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407123⟩, True.intro⟩, step407124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265737 : Forces 13 101 13 [1,5,0,9,11,2,8,0,12,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355481
  decide +kernel

theorem step265738 : Forces 13 101 13 [1,5,0,9,11,2,8,0,0,12,4,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step177800 : Forces 13 101 12 [1,5,0,9,11,2,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step265734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265736⟩, step265737⟩, step265738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265739 : Forces 13 101 13 [1,5,0,9,0,2,8,11,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265740 : Forces 13 101 13 [1,5,12,9,0,2,8,11,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step265741 : Forces 13 101 13 [1,5,0,9,12,2,8,11,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step355482 : Forces 13 101 14 [1,5,0,9,0,2,8,11,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355483 : Forces 13 101 14 [1,5,13,9,0,2,8,11,12,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step355484 : Forces 13 101 14 [1,5,0,9,13,2,8,11,12,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step407125 : Forces 13 101 15 [1,5,0,9,0,2,8,11,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407126 : Forces 13 101 15 [1,5,14,9,0,2,8,11,12,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step407127 : Forces 13 101 15 [1,5,0,9,14,2,8,11,12,13,4,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step355485 : Forces 13 101 14 [1,5,0,9,0,2,8,11,12,13,4,3] [] Required := by
  refine splitGap ?_ step407125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407126⟩, True.intro⟩, step407127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265742 : Forces 13 101 13 [1,5,0,9,0,2,8,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step355482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355483⟩, True.intro⟩, step355484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265743 : Forces 13 101 13 [1,5,0,9,0,2,8,11,0,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177801 : Forces 13 101 12 [1,5,0,9,0,2,8,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step265739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265740⟩, True.intro⟩, step265741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265742⟩, step265743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265744 : Forces 13 101 13 [1,5,0,9,0,2,8,0,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355486 : Forces 13 101 14 [1,5,12,9,0,2,8,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355487 : Forces 13 101 14 [1,5,12,9,13,2,8,0,11,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step355488 : Forces 13 101 14 [1,5,12,9,0,2,8,13,11,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step355489 : Forces 13 101 14 [1,5,12,9,0,2,8,0,11,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step265745 : Forces 13 101 13 [1,5,12,9,0,2,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step355486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355487⟩, True.intro⟩, True.intro⟩, step355488⟩, True.intro⟩, step355489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355490 : Forces 13 101 14 [1,5,0,9,12,2,8,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355491 : Forces 13 101 14 [1,5,13,9,12,2,8,0,11,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step355492 : Forces 13 101 14 [1,5,0,9,12,2,8,13,11,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355493 : Forces 13 101 14 [1,5,0,9,12,2,8,0,11,13,4,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step265746 : Forces 13 101 13 [1,5,0,9,12,2,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step355490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355492⟩, True.intro⟩, step355493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355494 : Forces 13 101 14 [1,5,0,9,0,2,8,12,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355495 : Forces 13 101 14 [1,5,13,9,0,2,8,12,11,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step355496 : Forces 13 101 14 [1,5,0,9,13,2,8,12,11,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355497 : Forces 13 101 14 [1,5,0,9,0,2,8,12,11,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265747 : Forces 13 101 13 [1,5,0,9,0,2,8,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step355494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355495⟩, True.intro⟩, step355496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355498 : Forces 13 101 14 [1,5,0,9,0,2,8,0,11,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355499 : Forces 13 101 14 [1,5,13,9,0,2,8,0,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355500 : Forces 13 101 14 [1,5,0,9,13,2,8,0,11,12,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step355501 : Forces 13 101 14 [1,5,0,9,0,2,8,13,11,12,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265748 : Forces 13 101 13 [1,5,0,9,0,2,8,0,11,12,4,3] [] Required := by
  refine splitGap ?_ step355498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355499⟩, True.intro⟩, step355500⟩, True.intro⟩, True.intro⟩, step355501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177802 : Forces 13 101 12 [1,5,0,9,0,2,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step265744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265745⟩, True.intro⟩, step265746⟩, True.intro⟩, True.intro⟩, step265747⟩, True.intro⟩, step265748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265749 : Forces 13 101 13 [1,5,0,9,0,2,8,0,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265750 : Forces 13 101 13 [1,5,12,9,0,2,8,0,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265751 : Forces 13 101 13 [1,5,0,9,12,2,8,0,0,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step355502 : Forces 13 101 14 [1,5,0,9,0,2,8,12,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355503 : Forces 13 101 14 [1,5,13,9,0,2,8,12,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355504 : Forces 13 101 14 [1,5,0,9,13,2,8,12,0,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step407128 : Forces 13 101 15 [1,5,0,9,0,2,8,12,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407129 : Forces 13 101 15 [1,5,14,9,0,2,8,12,13,11,4,3] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step407130 : Forces 13 101 15 [1,5,0,9,14,2,8,12,13,11,4,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step355505 : Forces 13 101 14 [1,5,0,9,0,2,8,12,13,11,4,3] [] Required := by
  refine splitGap ?_ step407128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407129⟩, True.intro⟩, step407130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265752 : Forces 13 101 13 [1,5,0,9,0,2,8,12,0,11,4,3] [] Required := by
  refine splitGap ?_ step355502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355503⟩, True.intro⟩, step355504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355506 : Forces 13 101 14 [1,5,0,9,0,2,8,0,12,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355507 : Forces 13 101 14 [1,5,13,9,0,2,8,0,12,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355508 : Forces 13 101 14 [1,5,0,9,13,2,8,0,12,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355509 : Forces 13 101 14 [1,5,0,9,0,2,8,13,12,11,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265753 : Forces 13 101 13 [1,5,0,9,0,2,8,0,12,11,4,3] [] Required := by
  refine splitGap ?_ step355506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355507⟩, True.intro⟩, step355508⟩, True.intro⟩, True.intro⟩, step355509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177803 : Forces 13 101 12 [1,5,0,9,0,2,8,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step265749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265750⟩, True.intro⟩, step265751⟩, True.intro⟩, True.intro⟩, step265752⟩, step265753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110709 : Forces 13 101 11 [1,5,0,9,0,2,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step177798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177799⟩, True.intro⟩, step177800⟩, True.intro⟩, True.intro⟩, step177801⟩, step177802⟩, step177803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58381 : Forces 13 101 10 [1,5,0,9,0,2,8,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step110709
  decide +kernel

theorem step58382 : Forces 13 101 10 [1,5,0,0,9,2,8,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5d321081218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step177804 : Forces 13 101 12 [1,5,0,0,0,2,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step177805 : Forces 13 101 12 [1,5,11,0,0,2,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step265754 : Forces 13 101 13 [1,5,0,11,0,2,8,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265755 : Forces 13 101 13 [1,5,12,11,0,2,8,9,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step355510 : Forces 13 101 14 [1,5,0,11,12,2,8,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355511 : Forces 13 101 14 [1,5,13,11,12,2,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step355512 : Forces 13 101 14 [1,5,0,11,12,2,8,9,13,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step355513 : Forces 13 101 14 [1,5,0,11,12,2,8,9,0,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step265756 : Forces 13 101 13 [1,5,0,11,12,2,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step355510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355512⟩, step355513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355514 : Forces 13 101 14 [1,5,0,11,0,2,8,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355515 : Forces 13 101 14 [1,5,13,11,0,2,8,9,12,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step407131 : Forces 13 101 15 [1,5,0,11,13,2,8,9,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407132 : Forces 13 101 15 [1,5,14,11,13,2,8,9,12,0,4,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step407133 : Forces 13 101 15 [1,5,0,11,13,2,8,9,12,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355516 : Forces 13 101 14 [1,5,0,11,13,2,8,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step407131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355517 : Forces 13 101 14 [1,5,0,11,0,2,8,9,12,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step265757 : Forces 13 101 13 [1,5,0,11,0,2,8,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step355514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355515⟩, True.intro⟩, step355516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265758 : Forces 13 101 13 [1,5,0,11,0,2,8,9,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177806 : Forces 13 101 12 [1,5,0,11,0,2,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step265754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265755⟩, True.intro⟩, step265756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265757⟩, step265758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177807 : Forces 13 101 12 [1,5,0,0,11,2,8,9,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step265759 : Forces 13 101 13 [1,5,0,0,0,2,8,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step265760 : Forces 13 101 13 [1,5,12,0,0,2,8,9,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step355518 : Forces 13 101 14 [1,5,0,12,0,2,8,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355519 : Forces 13 101 14 [1,5,13,12,0,2,8,9,11,0,4,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step407134 : Forces 13 101 15 [1,5,0,12,13,2,8,9,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407135 : Forces 13 101 15 [1,5,14,12,13,2,8,9,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407136 : Forces 13 101 15 [1,5,0,12,13,2,8,9,11,14,4,3] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step355520 : Forces 13 101 14 [1,5,0,12,13,2,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step407134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355521 : Forces 13 101 14 [1,5,0,12,0,2,8,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265761 : Forces 13 101 13 [1,5,0,12,0,2,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step355518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355519⟩, True.intro⟩, step355520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355522 : Forces 13 101 14 [1,5,0,0,12,2,8,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355523 : Forces 13 101 14 [1,5,13,0,12,2,8,9,11,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step433476 : Forces 13 101 16 [1,5,0,13,12,2,8,9,11,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433477 : Forces 13 101 16 [1,5,15,13,12,2,8,9,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step433478 : Forces 13 101 16 [1,5,0,13,12,2,8,9,11,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407137 : Forces 13 101 15 [1,5,0,13,12,2,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step433476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355524 : Forces 13 101 14 [1,5,0,13,12,2,8,9,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407137
  decide +kernel

theorem step355525 : Forces 13 101 14 [1,5,0,0,12,2,8,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265762 : Forces 13 101 13 [1,5,0,0,12,2,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step355522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355523⟩, step355524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265763 : Forces 13 101 13 [1,5,0,0,0,2,8,9,11,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177808 : Forces 13 101 12 [1,5,0,0,0,2,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step265759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265760⟩, step265761⟩, step265762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177809 : Forces 13 101 12 [1,5,0,0,0,2,8,9,0,11,4,3] [] Required := by
  refine priced 10003 [(556,p 0xc96940949c4a4c44d24418820c2),(1666,p 0x264a503491c318818c2),(1667,p 0x94a469218c6)] ?_
  decide +kernel

theorem step110710 : Forces 13 101 11 [1,5,0,0,0,2,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step177804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177805⟩, step177806⟩, step177807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177808⟩, step177809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58383 : Forces 13 101 10 [1,5,0,0,0,2,8,9,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step110710
  decide +kernel

theorem step177810 : Forces 13 101 12 [1,5,0,0,0,2,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265764 : Forces 13 101 13 [1,5,11,0,0,2,8,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step355526 : Forces 13 101 14 [1,5,11,12,0,2,8,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355527 : Forces 13 101 14 [1,5,11,12,13,2,8,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355528 : Forces 13 101 14 [1,5,11,12,0,2,8,13,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step355529 : Forces 13 101 14 [1,5,11,12,0,2,8,0,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265765 : Forces 13 101 13 [1,5,11,12,0,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step355526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355527⟩, True.intro⟩, True.intro⟩, step355528⟩, True.intro⟩, step355529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265766 : Forces 13 101 13 [1,5,11,0,12,2,8,0,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step355530 : Forces 13 101 14 [1,5,11,0,0,2,8,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step355531 : Forces 13 101 14 [1,5,11,13,0,2,8,12,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step407138 : Forces 13 101 15 [1,5,11,0,13,2,8,12,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407139 : Forces 13 101 15 [1,5,11,14,13,2,8,12,9,0,4,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step407140 : Forces 13 101 15 [1,5,11,0,13,2,8,12,9,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355532 : Forces 13 101 14 [1,5,11,0,13,2,8,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step407138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355533 : Forces 13 101 14 [1,5,11,0,0,2,8,12,9,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265767 : Forces 13 101 13 [1,5,11,0,0,2,8,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step355530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355531⟩, step355532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265768 : Forces 13 101 13 [1,5,11,0,0,2,8,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177811 : Forces 13 101 12 [1,5,11,0,0,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265765⟩, step265766⟩, True.intro⟩, True.intro⟩, step265767⟩, True.intro⟩, step265768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265769 : Forces 13 101 13 [1,5,0,11,0,2,8,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355534 : Forces 13 101 14 [1,5,12,11,0,2,8,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355535 : Forces 13 101 14 [1,5,12,11,13,2,8,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355536 : Forces 13 101 14 [1,5,12,11,0,2,8,13,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step355537 : Forces 13 101 14 [1,5,12,11,0,2,8,0,9,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step265770 : Forces 13 101 13 [1,5,12,11,0,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step355534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355535⟩, True.intro⟩, True.intro⟩, step355536⟩, True.intro⟩, step355537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355538 : Forces 13 101 14 [1,5,0,11,12,2,8,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433479 : Forces 13 101 16 [1,5,13,11,12,2,8,0,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433480 : Forces 13 101 16 [1,5,13,11,12,2,8,15,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step433481 : Forces 13 101 16 [1,5,13,11,12,2,8,0,9,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407141 : Forces 13 101 15 [1,5,13,11,12,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step433479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433480⟩, True.intro⟩, step433481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355539 : Forces 13 101 14 [1,5,13,11,12,2,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407141
  decide +kernel

theorem step355540 : Forces 13 101 14 [1,5,0,11,12,2,8,13,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step355541 : Forces 13 101 14 [1,5,0,11,12,2,8,0,9,13,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step265771 : Forces 13 101 13 [1,5,0,11,12,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step355538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355540⟩, True.intro⟩, step355541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355542 : Forces 13 101 14 [1,5,0,11,0,2,8,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355543 : Forces 13 101 14 [1,5,13,11,0,2,8,12,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step407142 : Forces 13 101 15 [1,5,0,11,13,2,8,12,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407143 : Forces 13 101 15 [1,5,14,11,13,2,8,12,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step407144 : Forces 13 101 15 [1,5,0,11,13,2,8,12,9,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355544 : Forces 13 101 14 [1,5,0,11,13,2,8,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step407142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355545 : Forces 13 101 14 [1,5,0,11,0,2,8,12,9,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265772 : Forces 13 101 13 [1,5,0,11,0,2,8,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step355542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355543⟩, True.intro⟩, step355544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355546 : Forces 13 101 14 [1,5,0,11,0,2,8,0,9,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355547 : Forces 13 101 14 [1,5,13,11,0,2,8,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407145 : Forces 13 101 15 [1,5,0,11,13,2,8,0,9,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407146 : Forces 13 101 15 [1,5,14,11,13,2,8,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407147 : Forces 13 101 15 [1,5,0,11,13,2,8,14,9,12,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355548 : Forces 13 101 14 [1,5,0,11,13,2,8,0,9,12,4,3] [] Required := by
  refine splitGap ?_ step407145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355549 : Forces 13 101 14 [1,5,0,11,0,2,8,13,9,12,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step265773 : Forces 13 101 13 [1,5,0,11,0,2,8,0,9,12,4,3] [] Required := by
  refine splitGap ?_ step355546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355547⟩, True.intro⟩, step355548⟩, True.intro⟩, True.intro⟩, step355549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177812 : Forces 13 101 12 [1,5,0,11,0,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265770⟩, True.intro⟩, step265771⟩, True.intro⟩, True.intro⟩, step265772⟩, True.intro⟩, step265773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265774 : Forces 13 101 13 [1,5,0,0,11,2,8,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407148 : Forces 13 101 15 [1,5,12,0,11,2,8,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433482 : Forces 13 101 16 [1,5,12,14,11,2,8,0,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433483 : Forces 13 101 16 [1,5,12,14,11,2,8,15,9,0,4,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step433484 : Forces 13 101 16 [1,5,12,14,11,2,8,0,9,15,4,3] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step407149 : Forces 13 101 15 [1,5,12,14,11,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step433482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433483⟩, True.intro⟩, step433484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433485 : Forces 13 101 16 [1,5,12,0,11,2,8,14,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433486 : Forces 13 101 16 [1,5,12,15,11,2,8,14,9,0,4,3] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step433487 : Forces 13 101 16 [1,5,12,0,11,2,8,14,9,15,4,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step407150 : Forces 13 101 15 [1,5,12,0,11,2,8,14,9,0,4,3] [] Required := by
  refine splitGap ?_ step433485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407151 : Forces 13 101 15 [1,5,12,0,11,2,8,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355550 : Forces 13 101 14 [1,5,12,0,11,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407150⟩, True.intro⟩, step407151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265775 : Forces 13 101 13 [1,5,12,0,11,2,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355550
  decide +kernel

theorem step407152 : Forces 13 101 15 [1,5,0,12,11,2,8,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433488 : Forces 13 101 16 [1,5,14,12,11,2,8,0,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433489 : Forces 13 101 16 [1,5,14,12,11,2,8,15,9,0,4,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step433490 : Forces 13 101 16 [1,5,14,12,11,2,8,0,9,15,4,3] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step407153 : Forces 13 101 15 [1,5,14,12,11,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step433488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433489⟩, True.intro⟩, step433490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407154 : Forces 13 101 15 [1,5,0,12,11,2,8,14,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step407155 : Forces 13 101 15 [1,5,0,12,11,2,8,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355551 : Forces 13 101 14 [1,5,0,12,11,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407154⟩, True.intro⟩, step407155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265776 : Forces 13 101 13 [1,5,0,12,11,2,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355551
  decide +kernel

theorem step265777 : Forces 13 101 13 [1,5,0,0,11,2,8,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step265778 : Forces 13 101 13 [1,5,0,0,11,2,8,0,9,12,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step177813 : Forces 13 101 12 [1,5,0,0,11,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265775⟩, step265776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265777⟩, True.intro⟩, step265778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265779 : Forces 13 101 13 [1,5,0,0,0,2,8,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step355552 : Forces 13 101 14 [1,5,12,0,0,2,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step355553 : Forces 13 101 14 [1,5,12,13,0,2,8,11,9,0,4,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step407156 : Forces 13 101 15 [1,5,12,0,13,2,8,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444957 : Forces 13 101 17 [1,5,12,14,13,2,8,11,9,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step444958 : Forces 13 101 17 [1,5,12,14,13,2,8,11,9,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433491 : Forces 13 101 16 [1,5,12,14,13,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step444957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407157 : Forces 13 101 15 [1,5,12,14,13,2,8,11,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step433491
  decide +kernel

theorem step407158 : Forces 13 101 15 [1,5,12,0,13,2,8,11,9,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355554 : Forces 13 101 14 [1,5,12,0,13,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step407156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355555 : Forces 13 101 14 [1,5,12,0,0,2,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265780 : Forces 13 101 13 [1,5,12,0,0,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355553⟩, step355554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355556 : Forces 13 101 14 [1,5,0,12,0,2,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355557 : Forces 13 101 14 [1,5,13,12,0,2,8,11,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step407159 : Forces 13 101 15 [1,5,0,12,13,2,8,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407160 : Forces 13 101 15 [1,5,14,12,13,2,8,11,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407161 : Forces 13 101 15 [1,5,0,12,13,2,8,11,9,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355558 : Forces 13 101 14 [1,5,0,12,13,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step407159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355559 : Forces 13 101 14 [1,5,0,12,0,2,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265781 : Forces 13 101 13 [1,5,0,12,0,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355557⟩, True.intro⟩, step355558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355560 : Forces 13 101 14 [1,5,0,0,12,2,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355561 : Forces 13 101 14 [1,5,13,0,12,2,8,11,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step433492 : Forces 13 101 16 [1,5,0,13,12,2,8,11,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433493 : Forces 13 101 16 [1,5,15,13,12,2,8,11,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step433494 : Forces 13 101 16 [1,5,0,13,12,2,8,11,9,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407162 : Forces 13 101 15 [1,5,0,13,12,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step433492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355562 : Forces 13 101 14 [1,5,0,13,12,2,8,11,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407162
  decide +kernel

theorem step355563 : Forces 13 101 14 [1,5,0,0,12,2,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265782 : Forces 13 101 13 [1,5,0,0,12,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355561⟩, step355562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265783 : Forces 13 101 13 [1,5,0,0,0,2,8,11,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177814 : Forces 13 101 12 [1,5,0,0,0,2,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step265779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265780⟩, step265781⟩, step265782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265784 : Forces 13 101 13 [1,5,0,0,0,2,8,0,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265785 : Forces 13 101 13 [1,5,12,0,0,2,8,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step355564 : Forces 13 101 14 [1,5,0,12,0,2,8,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355565 : Forces 13 101 14 [1,5,13,12,0,2,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355566 : Forces 13 101 14 [1,5,0,12,13,2,8,0,9,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355567 : Forces 13 101 14 [1,5,0,12,0,2,8,13,9,11,4,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step265786 : Forces 13 101 13 [1,5,0,12,0,2,8,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step355564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355565⟩, True.intro⟩, step355566⟩, True.intro⟩, True.intro⟩, step355567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265787 : Forces 13 101 13 [1,5,0,0,12,2,8,0,9,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x13210710830d24318818c2)] ?_
  decide +kernel

theorem step265788 : Forces 13 101 13 [1,5,0,0,0,2,8,12,9,11,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177815 : Forces 13 101 12 [1,5,0,0,0,2,8,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step265784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265785⟩, step265786⟩, step265787⟩, True.intro⟩, True.intro⟩, step265788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110711 : Forces 13 101 11 [1,5,0,0,0,2,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177811⟩, step177812⟩, step177813⟩, True.intro⟩, True.intro⟩, step177814⟩, True.intro⟩, step177815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58384 : Forces 13 101 10 [1,5,0,0,0,2,8,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step110711
  decide +kernel

theorem step58385 : Forces 13 101 10 [1,5,0,0,0,2,8,0,0,9,4,3] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step26830 : Forces 13 101 9 [1,5,0,0,0,2,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step58379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58380⟩, step58381⟩, step58382⟩, True.intro⟩, True.intro⟩, step58383⟩, step58384⟩, step58385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58386 : Forces 13 101 10 [1,5,0,0,0,2,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110712 : Forces 13 101 11 [1,5,9,0,0,2,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step177816 : Forces 13 101 12 [1,5,9,10,0,2,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step177817 : Forces 13 101 12 [1,5,9,10,11,2,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177818 : Forces 13 101 12 [1,5,9,10,0,2,11,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step177819 : Forces 13 101 12 [1,5,9,10,0,2,0,8,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177820 : Forces 13 101 12 [1,5,9,10,0,2,0,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110713 : Forces 13 101 11 [1,5,9,10,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step177816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177817⟩, True.intro⟩, step177818⟩, True.intro⟩, step177819⟩, step177820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177821 : Forces 13 101 12 [1,5,9,0,10,2,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step177822 : Forces 13 101 12 [1,5,9,11,10,2,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177823 : Forces 13 101 12 [1,5,9,0,10,2,11,8,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step355568 : Forces 13 101 14 [1,5,9,0,10,2,0,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355569 : Forces 13 101 14 [1,5,9,13,10,2,0,8,11,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355570 : Forces 13 101 14 [1,5,9,0,10,2,13,8,11,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step355571 : Forces 13 101 14 [1,5,9,0,10,2,0,8,11,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x3c73982108),(1,p 0x2108)] ?_
  decide +kernel

theorem step265789 : Forces 13 101 13 [1,5,9,0,10,2,0,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step355568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355569⟩, True.intro⟩, True.intro⟩, step355570⟩, True.intro⟩, True.intro⟩, step355571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177824 : Forces 13 101 12 [1,5,9,0,10,2,0,8,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265789
  decide +kernel

theorem step177825 : Forces 13 101 12 [1,5,9,0,10,2,0,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110714 : Forces 13 101 11 [1,5,9,0,10,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step177821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177822⟩, True.intro⟩, True.intro⟩, step177823⟩, True.intro⟩, step177824⟩, step177825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110715 : Forces 13 101 11 [1,5,9,0,0,2,10,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step177826 : Forces 13 101 12 [1,5,9,0,0,2,0,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265790 : Forces 13 101 13 [1,5,9,11,0,2,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265791 : Forces 13 101 13 [1,5,9,11,12,2,0,8,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step265792 : Forces 13 101 13 [1,5,9,11,0,2,12,8,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step265793 : Forces 13 101 13 [1,5,9,11,0,2,0,8,10,12,4,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step177827 : Forces 13 101 12 [1,5,9,11,0,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265791⟩, True.intro⟩, step265792⟩, True.intro⟩, True.intro⟩, step265793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265794 : Forces 13 101 13 [1,5,9,0,11,2,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265795 : Forces 13 101 13 [1,5,9,12,11,2,0,8,10,0,4,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265796 : Forces 13 101 13 [1,5,9,0,11,2,12,8,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step265797 : Forces 13 101 13 [1,5,9,0,11,2,0,8,10,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x3c73982108),(1,p 0x2108)] ?_
  decide +kernel

theorem step177828 : Forces 13 101 12 [1,5,9,0,11,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265795⟩, True.intro⟩, True.intro⟩, step265796⟩, True.intro⟩, True.intro⟩, step265797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177829 : Forces 13 101 12 [1,5,9,0,0,2,11,8,10,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5286922106)] ?_
  decide +kernel

theorem step177830 : Forces 13 101 12 [1,5,9,0,0,2,0,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step110716 : Forces 13 101 11 [1,5,9,0,0,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step177826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177827⟩, step177828⟩, True.intro⟩, step177829⟩, True.intro⟩, True.intro⟩, step177830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110717 : Forces 13 101 11 [1,5,9,0,0,2,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step58387 : Forces 13 101 10 [1,5,9,0,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step110712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110713⟩, step110714⟩, True.intro⟩, step110715⟩, True.intro⟩, step110716⟩, step110717⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
