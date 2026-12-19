import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72600 : Forces 13 101 10 [1,3,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step72601 : Forces 13 101 10 [1,3,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step131908 : Forces 13 101 11 [1,3,0,9,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131909 : Forces 13 101 11 [1,3,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207653 : Forces 13 101 12 [1,3,0,9,10,8,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207654 : Forces 13 101 12 [1,3,11,9,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299552 : Forces 13 101 13 [1,3,0,9,10,8,6,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299553 : Forces 13 101 13 [1,3,12,9,10,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step375199 : Forces 13 101 14 [1,3,0,9,10,8,6,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375200 : Forces 13 101 14 [1,3,13,9,10,8,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375201 : Forces 13 101 14 [1,3,0,9,10,8,6,11,12,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299554 : Forces 13 101 13 [1,3,0,9,10,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step375199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299555 : Forces 13 101 13 [1,3,0,9,10,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207655 : Forces 13 101 12 [1,3,0,9,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step299552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299554⟩, step299555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299556 : Forces 13 101 13 [1,3,0,9,10,8,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299557 : Forces 13 101 13 [1,3,12,9,10,8,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step299558 : Forces 13 101 13 [1,3,0,9,10,8,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step299559 : Forces 13 101 13 [1,3,0,9,10,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207656 : Forces 13 101 12 [1,3,0,9,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299558⟩, True.intro⟩, step299559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207657 : Forces 13 101 12 [1,3,0,9,10,8,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131910 : Forces 13 101 11 [1,3,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207655⟩, step207656⟩, step207657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207658 : Forces 13 101 12 [1,3,0,9,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207659 : Forces 13 101 12 [1,3,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step299560 : Forces 13 101 13 [1,3,0,9,11,8,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299561 : Forces 13 101 13 [1,3,12,9,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299562 : Forces 13 101 13 [1,3,0,9,11,8,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299563 : Forces 13 101 13 [1,3,0,9,11,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207660 : Forces 13 101 12 [1,3,0,9,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299562⟩, step299563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299564 : Forces 13 101 13 [1,3,0,9,0,8,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299565 : Forces 13 101 13 [1,3,12,9,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step299566 : Forces 13 101 13 [1,3,0,9,12,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375202 : Forces 13 101 14 [1,3,0,9,0,8,6,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375203 : Forces 13 101 14 [1,3,13,9,0,8,6,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375204 : Forces 13 101 14 [1,3,0,9,13,8,6,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step299567 : Forces 13 101 13 [1,3,0,9,0,8,6,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step375202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375203⟩, True.intro⟩, step375204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207661 : Forces 13 101 12 [1,3,0,9,0,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299565⟩, True.intro⟩, step299566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207662 : Forces 13 101 12 [1,3,0,9,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131911 : Forces 13 101 11 [1,3,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207659⟩, True.intro⟩, step207660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207661⟩, step207662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207663 : Forces 13 101 12 [1,3,0,9,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207664 : Forces 13 101 12 [1,3,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299568 : Forces 13 101 13 [1,3,0,9,11,8,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299569 : Forces 13 101 13 [1,3,12,9,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step299570 : Forces 13 101 13 [1,3,0,9,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299571 : Forces 13 101 13 [1,3,0,9,11,8,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207665 : Forces 13 101 12 [1,3,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step299568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299570⟩, True.intro⟩, step299571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299572 : Forces 13 101 13 [1,3,0,9,0,8,6,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299573 : Forces 13 101 13 [1,3,12,9,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step299574 : Forces 13 101 13 [1,3,0,9,12,8,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299575 : Forces 13 101 13 [1,3,0,9,0,8,6,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207666 : Forces 13 101 12 [1,3,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step299572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299573⟩, True.intro⟩, step299574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299576 : Forces 13 101 13 [1,3,0,9,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299577 : Forces 13 101 13 [1,3,12,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299578 : Forces 13 101 13 [1,3,0,9,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step299579 : Forces 13 101 13 [1,3,0,9,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207667 : Forces 13 101 12 [1,3,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299577⟩, True.intro⟩, step299578⟩, True.intro⟩, True.intro⟩, step299579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131912 : Forces 13 101 11 [1,3,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207664⟩, True.intro⟩, step207665⟩, True.intro⟩, True.intro⟩, step207666⟩, True.intro⟩, step207667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207668 : Forces 13 101 12 [1,3,0,9,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step207669 : Forces 13 101 12 [1,3,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299580 : Forces 13 101 13 [1,3,0,9,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299581 : Forces 13 101 13 [1,3,12,9,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375205 : Forces 13 101 14 [1,3,0,9,11,8,6,12,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375206 : Forces 13 101 14 [1,3,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375207 : Forces 13 101 14 [1,3,0,9,11,8,6,12,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step299582 : Forces 13 101 13 [1,3,0,9,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step375205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375208 : Forces 13 101 14 [1,3,0,9,11,8,6,0,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375209 : Forces 13 101 14 [1,3,13,9,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375210 : Forces 13 101 14 [1,3,0,9,11,8,6,13,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step299583 : Forces 13 101 13 [1,3,0,9,11,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step375208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207670 : Forces 13 101 12 [1,3,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step299580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299582⟩, step299583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207671 : Forces 13 101 12 [1,3,0,9,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step299584 : Forces 13 101 13 [1,3,0,9,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299585 : Forces 13 101 13 [1,3,12,9,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299586 : Forces 13 101 13 [1,3,0,9,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step299587 : Forces 13 101 13 [1,3,0,9,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207672 : Forces 13 101 12 [1,3,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step299584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299585⟩, True.intro⟩, step299586⟩, True.intro⟩, True.intro⟩, step299587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131913 : Forces 13 101 11 [1,3,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step207668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207669⟩, True.intro⟩, step207670⟩, True.intro⟩, True.intro⟩, step207671⟩, step207672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72602 : Forces 13 101 10 [1,3,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131909⟩, True.intro⟩, step131910⟩, True.intro⟩, True.intro⟩, step131911⟩, step131912⟩, step131913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131914 : Forces 13 101 11 [1,3,0,0,9,8,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131915 : Forces 13 101 11 [1,3,10,0,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207673 : Forces 13 101 12 [1,3,0,10,9,8,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207674 : Forces 13 101 12 [1,3,11,10,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step207675 : Forces 13 101 12 [1,3,0,10,9,8,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step299588 : Forces 13 101 13 [1,3,0,10,9,8,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375211 : Forces 13 101 14 [1,3,12,10,9,8,6,0,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375212 : Forces 13 101 14 [1,3,12,10,9,8,6,13,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step375213 : Forces 13 101 14 [1,3,12,10,9,8,6,0,11,13,5,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step299589 : Forces 13 101 13 [1,3,12,10,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step375211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375212⟩, True.intro⟩, step375213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299590 : Forces 13 101 13 [1,3,0,10,9,8,6,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step299591 : Forces 13 101 13 [1,3,0,10,9,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207676 : Forces 13 101 12 [1,3,0,10,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299590⟩, True.intro⟩, step299591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299592 : Forces 13 101 13 [1,3,0,10,9,8,6,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299593 : Forces 13 101 13 [1,3,12,10,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299594 : Forces 13 101 13 [1,3,0,10,9,8,6,12,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step299595 : Forces 13 101 13 [1,3,0,10,9,8,6,0,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step207677 : Forces 13 101 12 [1,3,0,10,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step299592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299594⟩, step299595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131916 : Forces 13 101 11 [1,3,0,10,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207675⟩, step207676⟩, step207677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207678 : Forces 13 101 12 [1,3,0,0,9,8,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207679 : Forces 13 101 12 [1,3,11,0,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299596 : Forces 13 101 13 [1,3,0,11,9,8,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299597 : Forces 13 101 13 [1,3,12,11,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299598 : Forces 13 101 13 [1,3,0,11,9,8,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299599 : Forces 13 101 13 [1,3,0,11,9,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207680 : Forces 13 101 12 [1,3,0,11,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299598⟩, step299599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299600 : Forces 13 101 13 [1,3,0,0,9,8,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299601 : Forces 13 101 13 [1,3,12,0,9,8,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299602 : Forces 13 101 13 [1,3,0,12,9,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299603 : Forces 13 101 13 [1,3,0,0,9,8,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207681 : Forces 13 101 12 [1,3,0,0,9,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299601⟩, step299602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207682 : Forces 13 101 12 [1,3,0,0,9,8,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131917 : Forces 13 101 11 [1,3,0,0,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207679⟩, step207680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207681⟩, step207682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207683 : Forces 13 101 12 [1,3,0,0,9,8,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207684 : Forces 13 101 12 [1,3,11,0,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299604 : Forces 13 101 13 [1,3,0,11,9,8,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299605 : Forces 13 101 13 [1,3,12,11,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step299606 : Forces 13 101 13 [1,3,0,11,9,8,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299607 : Forces 13 101 13 [1,3,0,11,9,8,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207685 : Forces 13 101 12 [1,3,0,11,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step299604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299606⟩, True.intro⟩, step299607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207686 : Forces 13 101 12 [1,3,0,0,9,8,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step299608 : Forces 13 101 13 [1,3,0,0,9,8,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step299609 : Forces 13 101 13 [1,3,12,0,9,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299610 : Forces 13 101 13 [1,3,0,12,9,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step299611 : Forces 13 101 13 [1,3,0,0,9,8,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207687 : Forces 13 101 12 [1,3,0,0,9,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299609⟩, step299610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131918 : Forces 13 101 11 [1,3,0,0,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207684⟩, step207685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207686⟩, True.intro⟩, step207687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131919 : Forces 13 101 11 [1,3,0,0,9,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72603 : Forces 13 101 10 [1,3,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131915⟩, step131916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131917⟩, step131918⟩, step131919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131920 : Forces 13 101 11 [1,3,0,0,0,8,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step131921 : Forces 13 101 11 [1,3,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207688 : Forces 13 101 12 [1,3,0,10,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207689 : Forces 13 101 12 [1,3,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299612 : Forces 13 101 13 [1,3,0,10,11,8,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299613 : Forces 13 101 13 [1,3,12,10,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299614 : Forces 13 101 13 [1,3,0,10,11,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299615 : Forces 13 101 13 [1,3,0,10,11,8,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207690 : Forces 13 101 12 [1,3,0,10,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299614⟩, step299615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299616 : Forces 13 101 13 [1,3,0,10,0,8,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299617 : Forces 13 101 13 [1,3,12,10,0,8,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step299618 : Forces 13 101 13 [1,3,0,10,12,8,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299619 : Forces 13 101 13 [1,3,0,10,0,8,6,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207691 : Forces 13 101 12 [1,3,0,10,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299617⟩, True.intro⟩, step299618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299620 : Forces 13 101 13 [1,3,0,10,0,8,6,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299621 : Forces 13 101 13 [1,3,12,10,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375214 : Forces 13 101 14 [1,3,0,10,12,8,6,9,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375215 : Forces 13 101 14 [1,3,13,10,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375216 : Forces 13 101 14 [1,3,0,10,12,8,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step299622 : Forces 13 101 13 [1,3,0,10,12,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step375214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299623 : Forces 13 101 13 [1,3,0,10,0,8,6,9,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207692 : Forces 13 101 12 [1,3,0,10,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step299620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299621⟩, True.intro⟩, step299622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131922 : Forces 13 101 11 [1,3,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207689⟩, True.intro⟩, step207690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207691⟩, step207692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207693 : Forces 13 101 12 [1,3,0,0,10,8,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207694 : Forces 13 101 12 [1,3,11,0,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299624 : Forces 13 101 13 [1,3,0,11,10,8,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299625 : Forces 13 101 13 [1,3,12,11,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299626 : Forces 13 101 13 [1,3,0,11,10,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375217 : Forces 13 101 14 [1,3,0,11,10,8,6,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375218 : Forces 13 101 14 [1,3,13,11,10,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step446252 : Forces 13 101 17 [1,3,0,11,10,8,6,9,13,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446253 : Forces 13 101 17 [1,3,16,11,10,8,6,9,13,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step437747 : Forces 13 101 16 [1,3,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine splitGap ?_ step446252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417038 : Forces 13 101 15 [1,3,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine advance 6 8 ?_ step437747
  decide +kernel

theorem step375219 : Forces 13 101 14 [1,3,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine advance 5 7 ?_ step417038
  decide +kernel

theorem step299627 : Forces 13 101 13 [1,3,0,11,10,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step375217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207695 : Forces 13 101 12 [1,3,0,11,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299626⟩, step299627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299628 : Forces 13 101 13 [1,3,0,0,10,8,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299629 : Forces 13 101 13 [1,3,12,0,10,8,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375220 : Forces 13 101 14 [1,3,0,12,10,8,6,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450919 : Forces 13 101 20 [1,3,13,12,10,8,6,9,11,0,5,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450920 : Forces 13 101 20 [1,3,13,12,10,8,6,9,11,19,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step450630 : Forces 13 101 19 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step450919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449755 : Forces 13 101 18 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step450630
  decide +kernel

theorem step446254 : Forces 13 101 17 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449755
  decide +kernel

theorem step437748 : Forces 13 101 16 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step446254
  decide +kernel

theorem step417039 : Forces 13 101 15 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step437748
  decide +kernel

theorem step375221 : Forces 13 101 14 [1,3,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine advance 5 7 ?_ step417039
  decide +kernel

theorem step375222 : Forces 13 101 14 [1,3,0,12,10,8,6,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299630 : Forces 13 101 13 [1,3,0,12,10,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step375220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299631 : Forces 13 101 13 [1,3,0,0,10,8,6,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207696 : Forces 13 101 12 [1,3,0,0,10,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299629⟩, step299630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207697 : Forces 13 101 12 [1,3,0,0,10,8,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131923 : Forces 13 101 11 [1,3,0,0,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207694⟩, step207695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207696⟩, step207697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207698 : Forces 13 101 12 [1,3,0,0,0,8,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207699 : Forces 13 101 12 [1,3,11,0,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299632 : Forces 13 101 13 [1,3,0,11,0,8,6,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299633 : Forces 13 101 13 [1,3,12,11,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299634 : Forces 13 101 13 [1,3,0,11,12,8,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step299635 : Forces 13 101 13 [1,3,0,11,0,8,6,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207700 : Forces 13 101 12 [1,3,0,11,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step299632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299633⟩, True.intro⟩, step299634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207701 : Forces 13 101 12 [1,3,0,0,11,8,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207702 : Forces 13 101 12 [1,3,0,0,0,8,6,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x44d24418820c2)] ?_
  decide +kernel

theorem step131924 : Forces 13 101 11 [1,3,0,0,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207699⟩, step207700⟩, step207701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131925 : Forces 13 101 11 [1,3,0,0,0,8,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72604 : Forces 13 101 10 [1,3,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131921⟩, step131922⟩, step131923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131924⟩, step131925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131926 : Forces 13 101 11 [1,3,0,0,0,8,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step131927 : Forces 13 101 11 [1,3,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207703 : Forces 13 101 12 [1,3,0,10,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207704 : Forces 13 101 12 [1,3,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299636 : Forces 13 101 13 [1,3,0,10,11,8,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299637 : Forces 13 101 13 [1,3,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step299638 : Forces 13 101 13 [1,3,0,10,11,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299639 : Forces 13 101 13 [1,3,0,10,11,8,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207705 : Forces 13 101 12 [1,3,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299638⟩, True.intro⟩, step299639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299640 : Forces 13 101 13 [1,3,0,10,0,8,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299641 : Forces 13 101 13 [1,3,12,10,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step299642 : Forces 13 101 13 [1,3,0,10,12,8,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299643 : Forces 13 101 13 [1,3,0,10,0,8,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207706 : Forces 13 101 12 [1,3,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299641⟩, True.intro⟩, step299642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299644 : Forces 13 101 13 [1,3,0,10,0,8,6,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299645 : Forces 13 101 13 [1,3,12,10,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299646 : Forces 13 101 13 [1,3,0,10,12,8,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step299647 : Forces 13 101 13 [1,3,0,10,0,8,6,12,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207707 : Forces 13 101 12 [1,3,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step299644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299645⟩, True.intro⟩, step299646⟩, True.intro⟩, True.intro⟩, step299647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131928 : Forces 13 101 11 [1,3,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207704⟩, True.intro⟩, step207705⟩, True.intro⟩, True.intro⟩, step207706⟩, True.intro⟩, step207707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207708 : Forces 13 101 12 [1,3,0,0,10,8,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207709 : Forces 13 101 12 [1,3,11,0,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299648 : Forces 13 101 13 [1,3,0,11,10,8,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375223 : Forces 13 101 14 [1,3,12,11,10,8,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375224 : Forces 13 101 14 [1,3,12,11,10,8,6,13,9,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375225 : Forces 13 101 14 [1,3,12,11,10,8,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299649 : Forces 13 101 13 [1,3,12,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step375223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375224⟩, True.intro⟩, step375225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299650 : Forces 13 101 13 [1,3,0,11,10,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299651 : Forces 13 101 13 [1,3,0,11,10,8,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step207710 : Forces 13 101 12 [1,3,0,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299650⟩, True.intro⟩, step299651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299652 : Forces 13 101 13 [1,3,0,0,10,8,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375226 : Forces 13 101 14 [1,3,12,0,10,8,6,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375227 : Forces 13 101 14 [1,3,12,13,10,8,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step375228 : Forces 13 101 14 [1,3,12,0,10,8,6,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299653 : Forces 13 101 13 [1,3,12,0,10,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step375226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375229 : Forces 13 101 14 [1,3,0,12,10,8,6,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375230 : Forces 13 101 14 [1,3,13,12,10,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375231 : Forces 13 101 14 [1,3,0,12,10,8,6,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299654 : Forces 13 101 13 [1,3,0,12,10,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step375229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299655 : Forces 13 101 13 [1,3,0,0,10,8,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207711 : Forces 13 101 12 [1,3,0,0,10,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299653⟩, step299654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207712 : Forces 13 101 12 [1,3,0,0,10,8,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131929 : Forces 13 101 11 [1,3,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207709⟩, step207710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207711⟩, True.intro⟩, step207712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207713 : Forces 13 101 12 [1,3,0,0,0,8,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207714 : Forces 13 101 12 [1,3,11,0,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step299656 : Forces 13 101 13 [1,3,0,11,0,8,6,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299657 : Forces 13 101 13 [1,3,12,11,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375232 : Forces 13 101 14 [1,3,0,11,12,8,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375233 : Forces 13 101 14 [1,3,13,11,12,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375234 : Forces 13 101 14 [1,3,0,11,12,8,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299658 : Forces 13 101 13 [1,3,0,11,12,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step375232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299659 : Forces 13 101 13 [1,3,0,11,0,8,6,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207715 : Forces 13 101 12 [1,3,0,11,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step299656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299657⟩, True.intro⟩, step299658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207716 : Forces 13 101 12 [1,3,0,0,11,8,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207717 : Forces 13 101 12 [1,3,0,0,0,8,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131930 : Forces 13 101 11 [1,3,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207714⟩, step207715⟩, step207716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207718 : Forces 13 101 12 [1,3,0,0,0,8,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207719 : Forces 13 101 12 [1,3,11,0,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299660 : Forces 13 101 13 [1,3,0,11,0,8,6,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299661 : Forces 13 101 13 [1,3,12,11,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299662 : Forces 13 101 13 [1,3,0,11,12,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step299663 : Forces 13 101 13 [1,3,0,11,0,8,6,12,9,10,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step207720 : Forces 13 101 12 [1,3,0,11,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step299660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299661⟩, True.intro⟩, step299662⟩, True.intro⟩, True.intro⟩, step299663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207721 : Forces 13 101 12 [1,3,0,0,11,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step207722 : Forces 13 101 12 [1,3,0,0,0,8,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step131931 : Forces 13 101 11 [1,3,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207719⟩, step207720⟩, step207721⟩, True.intro⟩, True.intro⟩, step207722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72605 : Forces 13 101 10 [1,3,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131927⟩, step131928⟩, step131929⟩, True.intro⟩, True.intro⟩, step131930⟩, True.intro⟩, step131931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72606 : Forces 13 101 10 [1,3,0,0,0,8,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33660 : Forces 13 101 9 [1,3,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72601⟩, step72602⟩, step72603⟩, True.intro⟩, True.intro⟩, step72604⟩, step72605⟩, step72606⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
