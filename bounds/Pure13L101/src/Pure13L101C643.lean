import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64624 : Forces 13 101 10 [1,6,0,4,0,8,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step64625 : Forces 13 101 10 [1,6,9,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step119005 : Forces 13 101 11 [1,6,0,4,9,8,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step119006 : Forces 13 101 11 [1,6,10,4,9,8,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step189054 : Forces 13 101 12 [1,6,0,4,9,8,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189055 : Forces 13 101 12 [1,6,11,4,9,8,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step189056 : Forces 13 101 12 [1,6,0,4,9,8,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step276527 : Forces 13 101 13 [1,6,0,4,9,8,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276528 : Forces 13 101 13 [1,6,12,4,9,8,10,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step410460 : Forces 13 101 15 [1,6,0,4,9,8,10,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410461 : Forces 13 101 15 [1,6,14,4,9,8,10,12,11,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step410462 : Forces 13 101 15 [1,6,0,4,9,8,10,12,11,14,2,3] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step361735 : Forces 13 101 14 [1,6,0,4,9,8,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step410460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276529 : Forces 13 101 13 [1,6,0,4,9,8,10,12,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361735
  decide +kernel

theorem step276530 : Forces 13 101 13 [1,6,0,4,9,8,10,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189057 : Forces 13 101 12 [1,6,0,4,9,8,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276529⟩, True.intro⟩, step276530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189058 : Forces 13 101 12 [1,6,0,4,9,8,10,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119007 : Forces 13 101 11 [1,6,0,4,9,8,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189056⟩, step189057⟩, step189058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189059 : Forces 13 101 12 [1,6,0,4,9,8,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189060 : Forces 13 101 12 [1,6,11,4,9,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step189061 : Forces 13 101 12 [1,6,0,4,9,8,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step189062 : Forces 13 101 12 [1,6,0,4,9,8,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step189063 : Forces 13 101 12 [1,6,0,4,9,8,0,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119008 : Forces 13 101 11 [1,6,0,4,9,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189061⟩, True.intro⟩, step189062⟩, step189063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189064 : Forces 13 101 12 [1,6,0,4,9,8,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189065 : Forces 13 101 12 [1,6,11,4,9,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step276531 : Forces 13 101 13 [1,6,0,4,9,8,11,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276532 : Forces 13 101 13 [1,6,12,4,9,8,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step410463 : Forces 13 101 15 [1,6,0,4,9,8,11,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410464 : Forces 13 101 15 [1,6,14,4,9,8,11,12,10,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step410465 : Forces 13 101 15 [1,6,0,4,9,8,11,12,10,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361736 : Forces 13 101 14 [1,6,0,4,9,8,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276533 : Forces 13 101 13 [1,6,0,4,9,8,11,12,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361736
  decide +kernel

theorem step276534 : Forces 13 101 13 [1,6,0,4,9,8,11,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189066 : Forces 13 101 12 [1,6,0,4,9,8,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step276531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276533⟩, True.intro⟩, step276534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189067 : Forces 13 101 12 [1,6,0,4,9,8,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step189068 : Forces 13 101 12 [1,6,0,4,9,8,0,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119009 : Forces 13 101 11 [1,6,0,4,9,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189066⟩, step189067⟩, True.intro⟩, step189068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119010 : Forces 13 101 11 [1,6,0,4,9,8,0,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step64626 : Forces 13 101 10 [1,6,0,4,9,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119007⟩, step119008⟩, step119009⟩, step119010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119011 : Forces 13 101 11 [1,6,0,4,0,8,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119012 : Forces 13 101 11 [1,6,10,4,0,8,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step189069 : Forces 13 101 12 [1,6,0,4,10,8,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189070 : Forces 13 101 12 [1,6,11,4,10,8,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step276535 : Forces 13 101 13 [1,6,0,4,10,8,9,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276536 : Forces 13 101 13 [1,6,12,4,10,8,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step361737 : Forces 13 101 14 [1,6,0,4,10,8,9,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361738 : Forces 13 101 14 [1,6,13,4,10,8,9,11,12,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step361739 : Forces 13 101 14 [1,6,0,4,10,8,9,11,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276537 : Forces 13 101 13 [1,6,0,4,10,8,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step361737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276538 : Forces 13 101 13 [1,6,0,4,10,8,9,11,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189071 : Forces 13 101 12 [1,6,0,4,10,8,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step276535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276537⟩, step276538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276539 : Forces 13 101 13 [1,6,0,4,10,8,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276540 : Forces 13 101 13 [1,6,12,4,10,8,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step361740 : Forces 13 101 14 [1,6,0,4,10,8,9,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361741 : Forces 13 101 14 [1,6,13,4,10,8,9,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step361742 : Forces 13 101 14 [1,6,0,4,10,8,9,12,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276541 : Forces 13 101 13 [1,6,0,4,10,8,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step361740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276542 : Forces 13 101 13 [1,6,0,4,10,8,9,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189072 : Forces 13 101 12 [1,6,0,4,10,8,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276541⟩, True.intro⟩, step276542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276543 : Forces 13 101 13 [1,6,0,4,10,8,9,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step276544 : Forces 13 101 13 [1,6,12,4,10,8,9,0,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435001 : Forces 13 101 16 [1,6,0,4,10,8,9,12,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435002 : Forces 13 101 16 [1,6,15,4,10,8,9,12,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step435003 : Forces 13 101 16 [1,6,0,4,10,8,9,12,15,11,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410466 : Forces 13 101 15 [1,6,0,4,10,8,9,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step435001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361743 : Forces 13 101 14 [1,6,0,4,10,8,9,12,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410466
  decide +kernel

theorem step276545 : Forces 13 101 13 [1,6,0,4,10,8,9,12,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361743
  decide +kernel

theorem step435004 : Forces 13 101 16 [1,6,0,4,10,8,9,0,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435005 : Forces 13 101 16 [1,6,15,4,10,8,9,0,12,11,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step435006 : Forces 13 101 16 [1,6,0,4,10,8,9,15,12,11,2,3] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step410467 : Forces 13 101 15 [1,6,0,4,10,8,9,0,12,11,2,3] [] Required := by
  refine splitGap ?_ step435004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361744 : Forces 13 101 14 [1,6,0,4,10,8,9,0,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410467
  decide +kernel

theorem step276546 : Forces 13 101 13 [1,6,0,4,10,8,9,0,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361744
  decide +kernel

theorem step189073 : Forces 13 101 12 [1,6,0,4,10,8,9,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step276543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276545⟩, step276546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119013 : Forces 13 101 11 [1,6,0,4,10,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189071⟩, step189072⟩, step189073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189074 : Forces 13 101 12 [1,6,0,4,0,8,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189075 : Forces 13 101 12 [1,6,11,4,0,8,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step189076 : Forces 13 101 12 [1,6,0,4,11,8,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276547 : Forces 13 101 13 [1,6,0,4,0,8,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276548 : Forces 13 101 13 [1,6,12,4,0,8,9,10,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step361745 : Forces 13 101 14 [1,6,0,4,12,8,9,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361746 : Forces 13 101 14 [1,6,13,4,12,8,9,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step361747 : Forces 13 101 14 [1,6,0,4,12,8,9,10,11,13,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step276549 : Forces 13 101 13 [1,6,0,4,12,8,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step361745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276550 : Forces 13 101 13 [1,6,0,4,0,8,9,10,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189077 : Forces 13 101 12 [1,6,0,4,0,8,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step276547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276548⟩, True.intro⟩, step276549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276551 : Forces 13 101 13 [1,6,0,4,0,8,9,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276552 : Forces 13 101 13 [1,6,12,4,0,8,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276553 : Forces 13 101 13 [1,6,0,4,12,8,9,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410468 : Forces 13 101 15 [1,6,0,4,0,8,9,10,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410469 : Forces 13 101 15 [1,6,14,4,0,8,9,10,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410470 : Forces 13 101 15 [1,6,0,4,14,8,9,10,12,11,2,3] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step361748 : Forces 13 101 14 [1,6,0,4,0,8,9,10,12,11,2,3] [] Required := by
  refine splitGap ?_ step410468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410469⟩, True.intro⟩, step410470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276554 : Forces 13 101 13 [1,6,0,4,0,8,9,10,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361748
  decide +kernel

theorem step189078 : Forces 13 101 12 [1,6,0,4,0,8,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step276551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276552⟩, True.intro⟩, step276553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119014 : Forces 13 101 11 [1,6,0,4,0,8,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189075⟩, True.intro⟩, step189076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189077⟩, step189078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189079 : Forces 13 101 12 [1,6,0,4,0,8,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189080 : Forces 13 101 12 [1,6,11,4,0,8,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step276555 : Forces 13 101 13 [1,6,0,4,11,8,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276556 : Forces 13 101 13 [1,6,12,4,11,8,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step361749 : Forces 13 101 14 [1,6,0,4,11,8,9,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361750 : Forces 13 101 14 [1,6,13,4,11,8,9,12,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step361751 : Forces 13 101 14 [1,6,0,4,11,8,9,12,10,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step276557 : Forces 13 101 13 [1,6,0,4,11,8,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step361749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276558 : Forces 13 101 13 [1,6,0,4,11,8,9,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189081 : Forces 13 101 12 [1,6,0,4,11,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step276555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276557⟩, True.intro⟩, step276558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276559 : Forces 13 101 13 [1,6,0,4,0,8,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step361752 : Forces 13 101 14 [1,6,12,4,0,8,9,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step361753 : Forces 13 101 14 [1,6,12,4,13,8,9,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step361754 : Forces 13 101 14 [1,6,12,4,0,8,9,11,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step276560 : Forces 13 101 13 [1,6,12,4,0,8,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step361752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276561 : Forces 13 101 13 [1,6,0,4,12,8,9,11,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step276562 : Forces 13 101 13 [1,6,0,4,0,8,9,11,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189082 : Forces 13 101 12 [1,6,0,4,0,8,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step276559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276560⟩, True.intro⟩, step276561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276563 : Forces 13 101 13 [1,6,0,4,0,8,9,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step276564 : Forces 13 101 13 [1,6,12,4,0,8,9,0,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276565 : Forces 13 101 13 [1,6,0,4,12,8,9,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step276566 : Forces 13 101 13 [1,6,0,4,0,8,9,12,10,11,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189083 : Forces 13 101 12 [1,6,0,4,0,8,9,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step276563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276564⟩, True.intro⟩, step276565⟩, True.intro⟩, True.intro⟩, step276566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119015 : Forces 13 101 11 [1,6,0,4,0,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189080⟩, True.intro⟩, step189081⟩, True.intro⟩, True.intro⟩, step189082⟩, True.intro⟩, step189083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189084 : Forces 13 101 12 [1,6,0,4,0,8,9,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step189085 : Forces 13 101 12 [1,6,11,4,0,8,9,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189086 : Forces 13 101 12 [1,6,0,4,11,8,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361755 : Forces 13 101 14 [1,6,0,4,0,8,9,11,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361756 : Forces 13 101 14 [1,6,13,4,0,8,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361757 : Forces 13 101 14 [1,6,0,4,13,8,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step361758 : Forces 13 101 14 [1,6,0,4,0,8,9,11,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276567 : Forces 13 101 13 [1,6,0,4,0,8,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step361755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361756⟩, True.intro⟩, step361757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189087 : Forces 13 101 12 [1,6,0,4,0,8,9,11,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276567
  decide +kernel

theorem step361759 : Forces 13 101 14 [1,6,0,4,0,8,9,0,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step361760 : Forces 13 101 14 [1,6,13,4,0,8,9,0,11,10,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361761 : Forces 13 101 14 [1,6,0,4,13,8,9,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step410471 : Forces 13 101 15 [1,6,0,4,0,8,9,13,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410472 : Forces 13 101 15 [1,6,14,4,0,8,9,13,11,10,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step410473 : Forces 13 101 15 [1,6,0,4,14,8,9,13,11,10,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step361762 : Forces 13 101 14 [1,6,0,4,0,8,9,13,11,10,2,3] [] Required := by
  refine splitGap ?_ step410471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410472⟩, True.intro⟩, step410473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276568 : Forces 13 101 13 [1,6,0,4,0,8,9,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step361759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361760⟩, True.intro⟩, step361761⟩, True.intro⟩, True.intro⟩, step361762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189088 : Forces 13 101 12 [1,6,0,4,0,8,9,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276568
  decide +kernel

theorem step119016 : Forces 13 101 11 [1,6,0,4,0,8,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step189084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189085⟩, True.intro⟩, step189086⟩, True.intro⟩, True.intro⟩, step189087⟩, step189088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64627 : Forces 13 101 10 [1,6,0,4,0,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119012⟩, True.intro⟩, step119013⟩, True.intro⟩, True.intro⟩, step119014⟩, step119015⟩, step119016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119017 : Forces 13 101 11 [1,6,0,4,0,8,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119018 : Forces 13 101 11 [1,6,10,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step189089 : Forces 13 101 12 [1,6,0,4,10,8,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189090 : Forces 13 101 12 [1,6,11,4,10,8,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step276569 : Forces 13 101 13 [1,6,0,4,10,8,11,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276570 : Forces 13 101 13 [1,6,12,4,10,8,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step361763 : Forces 13 101 14 [1,6,0,4,10,8,11,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361764 : Forces 13 101 14 [1,6,13,4,10,8,11,9,12,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361765 : Forces 13 101 14 [1,6,0,4,10,8,11,9,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276571 : Forces 13 101 13 [1,6,0,4,10,8,11,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step361763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276572 : Forces 13 101 13 [1,6,0,4,10,8,11,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189091 : Forces 13 101 12 [1,6,0,4,10,8,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step276569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276571⟩, step276572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276573 : Forces 13 101 13 [1,6,0,4,10,8,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276574 : Forces 13 101 13 [1,6,12,4,10,8,0,9,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step276575 : Forces 13 101 13 [1,6,0,4,10,8,12,9,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276576 : Forces 13 101 13 [1,6,0,4,10,8,0,9,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189092 : Forces 13 101 12 [1,6,0,4,10,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step276573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276575⟩, True.intro⟩, True.intro⟩, step276576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276577 : Forces 13 101 13 [1,6,0,4,10,8,0,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step276578 : Forces 13 101 13 [1,6,12,4,10,8,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435007 : Forces 13 101 16 [1,6,0,4,10,8,12,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435008 : Forces 13 101 16 [1,6,15,4,10,8,12,9,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step449507 : Forces 13 101 18 [1,6,0,4,10,8,12,9,15,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449508 : Forces 13 101 18 [1,6,17,4,10,8,12,9,15,11,2,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step445536 : Forces 13 101 17 [1,6,0,4,10,8,12,9,15,11,2,3] [] Required := by
  refine splitGap ?_ step449507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435009 : Forces 13 101 16 [1,6,0,4,10,8,12,9,15,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445536
  decide +kernel

theorem step410474 : Forces 13 101 15 [1,6,0,4,10,8,12,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step435007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361766 : Forces 13 101 14 [1,6,0,4,10,8,12,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410474
  decide +kernel

theorem step276579 : Forces 13 101 13 [1,6,0,4,10,8,12,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361766
  decide +kernel

theorem step435010 : Forces 13 101 16 [1,6,0,4,10,8,0,9,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435011 : Forces 13 101 16 [1,6,15,4,10,8,0,9,12,11,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step435012 : Forces 13 101 16 [1,6,0,4,10,8,15,9,12,11,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step410475 : Forces 13 101 15 [1,6,0,4,10,8,0,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step435010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361767 : Forces 13 101 14 [1,6,0,4,10,8,0,9,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410475
  decide +kernel

theorem step276580 : Forces 13 101 13 [1,6,0,4,10,8,0,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361767
  decide +kernel

theorem step189093 : Forces 13 101 12 [1,6,0,4,10,8,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step276577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276579⟩, True.intro⟩, step276580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119019 : Forces 13 101 11 [1,6,0,4,10,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189091⟩, True.intro⟩, step189092⟩, step189093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189094 : Forces 13 101 12 [1,6,0,4,0,8,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189095 : Forces 13 101 12 [1,6,11,4,0,8,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step189096 : Forces 13 101 12 [1,6,0,4,11,8,10,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276581 : Forces 13 101 13 [1,6,0,4,0,8,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276582 : Forces 13 101 13 [1,6,12,4,0,8,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step276583 : Forces 13 101 13 [1,6,0,4,12,8,10,9,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step361768 : Forces 13 101 14 [1,6,0,4,0,8,10,9,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step361769 : Forces 13 101 14 [1,6,13,4,0,8,10,9,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361770 : Forces 13 101 14 [1,6,0,4,13,8,10,9,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step276584 : Forces 13 101 13 [1,6,0,4,0,8,10,9,11,12,2,3] [] Required := by
  refine splitGap ?_ step361768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361769⟩, True.intro⟩, step361770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189097 : Forces 13 101 12 [1,6,0,4,0,8,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step276581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276582⟩, True.intro⟩, step276583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276585 : Forces 13 101 13 [1,6,0,4,0,8,10,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276586 : Forces 13 101 13 [1,6,12,4,0,8,10,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276587 : Forces 13 101 13 [1,6,0,4,12,8,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410476 : Forces 13 101 15 [1,6,0,4,0,8,10,9,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410477 : Forces 13 101 15 [1,6,14,4,0,8,10,9,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410478 : Forces 13 101 15 [1,6,0,4,14,8,10,9,12,11,2,3] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step361771 : Forces 13 101 14 [1,6,0,4,0,8,10,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step410476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410477⟩, True.intro⟩, step410478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276588 : Forces 13 101 13 [1,6,0,4,0,8,10,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361771
  decide +kernel

theorem step189098 : Forces 13 101 12 [1,6,0,4,0,8,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step276585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276586⟩, True.intro⟩, step276587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119020 : Forces 13 101 11 [1,6,0,4,0,8,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189095⟩, True.intro⟩, step189096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189097⟩, step189098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189099 : Forces 13 101 12 [1,6,0,4,0,8,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276589 : Forces 13 101 13 [1,6,11,4,0,8,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step276590 : Forces 13 101 13 [1,6,11,4,12,8,0,9,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step276591 : Forces 13 101 13 [1,6,11,4,0,8,12,9,10,0,2,3] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step276592 : Forces 13 101 13 [1,6,11,4,0,8,0,9,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189100 : Forces 13 101 12 [1,6,11,4,0,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step276589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276590⟩, True.intro⟩, step276591⟩, True.intro⟩, True.intro⟩, step276592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189101 : Forces 13 101 12 [1,6,0,4,11,8,0,9,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step189102 : Forces 13 101 12 [1,6,0,4,0,8,11,9,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276593 : Forces 13 101 13 [1,6,0,4,0,8,0,9,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276594 : Forces 13 101 13 [1,6,12,4,0,8,0,9,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276595 : Forces 13 101 13 [1,6,0,4,12,8,0,9,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step276596 : Forces 13 101 13 [1,6,0,4,0,8,12,9,10,11,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189103 : Forces 13 101 12 [1,6,0,4,0,8,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step276593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276594⟩, True.intro⟩, step276595⟩, True.intro⟩, step276596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119021 : Forces 13 101 11 [1,6,0,4,0,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step189099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189100⟩, True.intro⟩, step189101⟩, True.intro⟩, step189102⟩, True.intro⟩, True.intro⟩, step189103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189104 : Forces 13 101 12 [1,6,0,4,0,8,0,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189105 : Forces 13 101 12 [1,6,11,4,0,8,0,9,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189106 : Forces 13 101 12 [1,6,0,4,11,8,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361772 : Forces 13 101 14 [1,6,0,4,0,8,11,9,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361773 : Forces 13 101 14 [1,6,13,4,0,8,11,9,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step410479 : Forces 13 101 15 [1,6,0,4,13,8,11,9,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410480 : Forces 13 101 15 [1,6,14,4,13,8,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step445537 : Forces 13 101 17 [1,6,0,4,13,8,11,9,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445538 : Forces 13 101 17 [1,6,16,4,13,8,11,9,14,10,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step435013 : Forces 13 101 16 [1,6,0,4,13,8,11,9,14,10,2,3] [] Required := by
  refine splitGap ?_ step445537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410481 : Forces 13 101 15 [1,6,0,4,13,8,11,9,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435013
  decide +kernel

theorem step361774 : Forces 13 101 14 [1,6,0,4,13,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step410479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361775 : Forces 13 101 14 [1,6,0,4,0,8,11,9,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276597 : Forces 13 101 13 [1,6,0,4,0,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step361772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361773⟩, True.intro⟩, step361774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189107 : Forces 13 101 12 [1,6,0,4,0,8,11,9,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276597
  decide +kernel

theorem step361776 : Forces 13 101 14 [1,6,0,4,0,8,0,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361777 : Forces 13 101 14 [1,6,13,4,0,8,0,9,11,10,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361778 : Forces 13 101 14 [1,6,0,4,13,8,0,9,11,10,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step361779 : Forces 13 101 14 [1,6,0,4,0,8,13,9,11,10,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step276598 : Forces 13 101 13 [1,6,0,4,0,8,0,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step361776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361777⟩, True.intro⟩, step361778⟩, True.intro⟩, step361779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189108 : Forces 13 101 12 [1,6,0,4,0,8,0,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276598
  decide +kernel

theorem step119022 : Forces 13 101 11 [1,6,0,4,0,8,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step189104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189105⟩, True.intro⟩, step189106⟩, True.intro⟩, step189107⟩, True.intro⟩, step189108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64628 : Forces 13 101 10 [1,6,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119018⟩, True.intro⟩, step119019⟩, True.intro⟩, step119020⟩, True.intro⟩, step119021⟩, step119022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119023 : Forces 13 101 11 [1,6,0,4,0,8,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119024 : Forces 13 101 11 [1,6,10,4,0,8,0,0,9,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step189109 : Forces 13 101 12 [1,6,0,4,10,8,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189110 : Forces 13 101 12 [1,6,11,4,10,8,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step276599 : Forces 13 101 13 [1,6,0,4,10,8,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276600 : Forces 13 101 13 [1,6,12,4,10,8,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step361780 : Forces 13 101 14 [1,6,0,4,10,8,11,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361781 : Forces 13 101 14 [1,6,13,4,10,8,11,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step361782 : Forces 13 101 14 [1,6,0,4,10,8,11,12,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276601 : Forces 13 101 13 [1,6,0,4,10,8,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step361780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276602 : Forces 13 101 13 [1,6,0,4,10,8,11,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189111 : Forces 13 101 12 [1,6,0,4,10,8,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step276599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276601⟩, True.intro⟩, step276602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276603 : Forces 13 101 13 [1,6,0,4,10,8,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276604 : Forces 13 101 13 [1,6,12,4,10,8,0,11,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step276605 : Forces 13 101 13 [1,6,0,4,10,8,12,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276606 : Forces 13 101 13 [1,6,0,4,10,8,0,11,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189112 : Forces 13 101 12 [1,6,0,4,10,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step276603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276605⟩, True.intro⟩, True.intro⟩, step276606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189113 : Forces 13 101 12 [1,6,0,4,10,8,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step119025 : Forces 13 101 11 [1,6,0,4,10,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189111⟩, step189112⟩, True.intro⟩, step189113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189114 : Forces 13 101 12 [1,6,0,4,0,8,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189115 : Forces 13 101 12 [1,6,11,4,0,8,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step276607 : Forces 13 101 13 [1,6,0,4,11,8,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276608 : Forces 13 101 13 [1,6,12,4,11,8,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step361783 : Forces 13 101 14 [1,6,0,4,11,8,10,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361784 : Forces 13 101 14 [1,6,13,4,11,8,10,12,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step361785 : Forces 13 101 14 [1,6,0,4,11,8,10,12,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step276609 : Forces 13 101 13 [1,6,0,4,11,8,10,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step361783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276610 : Forces 13 101 13 [1,6,0,4,11,8,10,0,9,12,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step189116 : Forces 13 101 12 [1,6,0,4,11,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step276607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276609⟩, True.intro⟩, step276610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276611 : Forces 13 101 13 [1,6,0,4,0,8,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276612 : Forces 13 101 13 [1,6,12,4,0,8,10,11,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step276613 : Forces 13 101 13 [1,6,0,4,12,8,10,11,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step276614 : Forces 13 101 13 [1,6,0,4,0,8,10,11,9,12,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189117 : Forces 13 101 12 [1,6,0,4,0,8,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step276611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276612⟩, True.intro⟩, step276613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276615 : Forces 13 101 13 [1,6,0,4,0,8,10,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step276616 : Forces 13 101 13 [1,6,12,4,0,8,10,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276617 : Forces 13 101 13 [1,6,0,4,12,8,10,0,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step276618 : Forces 13 101 13 [1,6,0,4,0,8,10,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step189118 : Forces 13 101 12 [1,6,0,4,0,8,10,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step276615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276616⟩, True.intro⟩, step276617⟩, True.intro⟩, True.intro⟩, step276618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119026 : Forces 13 101 11 [1,6,0,4,0,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189115⟩, True.intro⟩, step189116⟩, True.intro⟩, True.intro⟩, step189117⟩, True.intro⟩, step189118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189119 : Forces 13 101 12 [1,6,0,4,0,8,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276619 : Forces 13 101 13 [1,6,11,4,0,8,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step276620 : Forces 13 101 13 [1,6,11,4,12,8,0,10,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step276621 : Forces 13 101 13 [1,6,11,4,0,8,12,10,9,0,2,3] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step276622 : Forces 13 101 13 [1,6,11,4,0,8,0,10,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189120 : Forces 13 101 12 [1,6,11,4,0,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step276619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276620⟩, True.intro⟩, step276621⟩, True.intro⟩, True.intro⟩, step276622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189121 : Forces 13 101 12 [1,6,0,4,11,8,0,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step189122 : Forces 13 101 12 [1,6,0,4,0,8,11,10,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276623 : Forces 13 101 13 [1,6,0,4,0,8,0,10,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276624 : Forces 13 101 13 [1,6,12,4,0,8,0,10,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276625 : Forces 13 101 13 [1,6,0,4,12,8,0,10,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step276626 : Forces 13 101 13 [1,6,0,4,0,8,12,10,9,11,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step189123 : Forces 13 101 12 [1,6,0,4,0,8,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step276623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276624⟩, True.intro⟩, step276625⟩, True.intro⟩, step276626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119027 : Forces 13 101 11 [1,6,0,4,0,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step189119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189120⟩, True.intro⟩, step189121⟩, True.intro⟩, step189122⟩, True.intro⟩, True.intro⟩, step189123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189124 : Forces 13 101 12 [1,6,0,4,0,8,0,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189125 : Forces 13 101 12 [1,6,11,4,0,8,0,0,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189126 : Forces 13 101 12 [1,6,0,4,11,8,0,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step189127 : Forces 13 101 12 [1,6,0,4,0,8,11,0,9,10,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step189128 : Forces 13 101 12 [1,6,0,4,0,8,0,11,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step119028 : Forces 13 101 11 [1,6,0,4,0,8,0,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step189124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189125⟩, True.intro⟩, step189126⟩, True.intro⟩, step189127⟩, step189128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64629 : Forces 13 101 10 [1,6,0,4,0,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119024⟩, True.intro⟩, step119025⟩, True.intro⟩, step119026⟩, step119027⟩, True.intro⟩, step119028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119029 : Forces 13 101 11 [1,6,0,4,0,8,0,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119030 : Forces 13 101 11 [1,6,10,4,0,8,0,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119031 : Forces 13 101 11 [1,6,0,4,10,8,0,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step276627 : Forces 13 101 13 [1,6,0,4,0,8,10,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step276628 : Forces 13 101 13 [1,6,12,4,0,8,10,0,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step361786 : Forces 13 101 14 [1,6,0,4,12,8,10,0,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step361787 : Forces 13 101 14 [1,6,13,4,12,8,10,0,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step435014 : Forces 13 101 16 [1,6,0,4,12,8,10,13,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435015 : Forces 13 101 16 [1,6,15,4,12,8,10,13,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435016 : Forces 13 101 16 [1,6,0,4,12,8,10,13,15,9,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step410482 : Forces 13 101 15 [1,6,0,4,12,8,10,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step435014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361788 : Forces 13 101 14 [1,6,0,4,12,8,10,13,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410482
  decide +kernel

theorem step361789 : Forces 13 101 14 [1,6,0,4,12,8,10,0,13,9,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step276629 : Forces 13 101 13 [1,6,0,4,12,8,10,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step361786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361788⟩, step361789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361790 : Forces 13 101 14 [1,6,0,4,0,8,10,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361791 : Forces 13 101 14 [1,6,13,4,0,8,10,12,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x1725281a3148)] ?_
  decide +kernel

theorem step435017 : Forces 13 101 16 [1,6,0,4,13,8,10,12,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435018 : Forces 13 101 16 [1,6,15,4,13,8,10,12,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step445539 : Forces 13 101 17 [1,6,0,4,13,8,10,12,15,9,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445540 : Forces 13 101 17 [1,6,16,4,13,8,10,12,15,9,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step435019 : Forces 13 101 16 [1,6,0,4,13,8,10,12,15,9,2,3] [] Required := by
  refine splitGap ?_ step445539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410483 : Forces 13 101 15 [1,6,0,4,13,8,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step435017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361792 : Forces 13 101 14 [1,6,0,4,13,8,10,12,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410483
  decide +kernel

theorem step361793 : Forces 13 101 14 [1,6,0,4,0,8,10,12,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step276630 : Forces 13 101 13 [1,6,0,4,0,8,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step361790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361791⟩, True.intro⟩, step361792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361794 : Forces 13 101 14 [1,6,0,4,0,8,10,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step361795 : Forces 13 101 14 [1,6,13,4,0,8,10,0,12,9,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361796 : Forces 13 101 14 [1,6,0,4,13,8,10,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step361797 : Forces 13 101 14 [1,6,0,4,0,8,10,13,12,9,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step276631 : Forces 13 101 13 [1,6,0,4,0,8,10,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step361794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361795⟩, True.intro⟩, step361796⟩, True.intro⟩, True.intro⟩, step361797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189129 : Forces 13 101 12 [1,6,0,4,0,8,10,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step276627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276628⟩, True.intro⟩, step276629⟩, True.intro⟩, True.intro⟩, step276630⟩, step276631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119032 : Forces 13 101 11 [1,6,0,4,0,8,10,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189129
  decide +kernel

theorem step276632 : Forces 13 101 13 [1,6,0,4,0,8,0,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276633 : Forces 13 101 13 [1,6,12,4,0,8,0,10,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc3462902946),(1,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step361798 : Forces 13 101 14 [1,6,0,4,12,8,0,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361799 : Forces 13 101 14 [1,6,13,4,12,8,0,10,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step435020 : Forces 13 101 16 [1,6,0,4,12,8,13,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435021 : Forces 13 101 16 [1,6,15,4,12,8,13,10,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435022 : Forces 13 101 16 [1,6,0,4,12,8,13,10,15,9,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step410484 : Forces 13 101 15 [1,6,0,4,12,8,13,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361800 : Forces 13 101 14 [1,6,0,4,12,8,13,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410484
  decide +kernel

theorem step361801 : Forces 13 101 14 [1,6,0,4,12,8,0,10,13,9,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step276634 : Forces 13 101 13 [1,6,0,4,12,8,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step361798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361800⟩, True.intro⟩, step361801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361802 : Forces 13 101 14 [1,6,0,4,0,8,12,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361803 : Forces 13 101 14 [1,6,13,4,0,8,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step435023 : Forces 13 101 16 [1,6,0,4,13,8,12,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435024 : Forces 13 101 16 [1,6,15,4,13,8,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step435025 : Forces 13 101 16 [1,6,0,4,13,8,12,10,15,9,2,3] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step410485 : Forces 13 101 15 [1,6,0,4,13,8,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361804 : Forces 13 101 14 [1,6,0,4,13,8,12,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410485
  decide +kernel

theorem step361805 : Forces 13 101 14 [1,6,0,4,0,8,12,10,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step276635 : Forces 13 101 13 [1,6,0,4,0,8,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step361802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361803⟩, True.intro⟩, step361804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276636 : Forces 13 101 13 [1,6,0,4,0,8,0,10,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step189130 : Forces 13 101 12 [1,6,0,4,0,8,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step276632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276633⟩, True.intro⟩, step276634⟩, True.intro⟩, step276635⟩, True.intro⟩, step276636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119033 : Forces 13 101 11 [1,6,0,4,0,8,0,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189130
  decide +kernel

theorem step119034 : Forces 13 101 11 [1,6,0,4,0,8,0,0,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x4d11ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step64630 : Forces 13 101 10 [1,6,0,4,0,8,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119030⟩, True.intro⟩, step119031⟩, True.intro⟩, step119032⟩, step119033⟩, step119034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30496 : Forces 13 101 9 [1,6,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64625⟩, True.intro⟩, step64626⟩, True.intro⟩, step64627⟩, step64628⟩, step64629⟩, step64630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64631 : Forces 13 101 10 [1,6,0,4,0,0,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step64632 : Forces 13 101 10 [1,6,9,4,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

end Pure13L101
