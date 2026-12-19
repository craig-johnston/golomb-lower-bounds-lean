import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23880 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23881 : Forces 13 101 9 [1,2,8,0,0,7,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53394 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53395 : Forces 13 101 10 [1,2,9,8,0,7,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169936 : Forces 13 101 12 [1,2,0,8,9,7,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169937 : Forces 13 101 12 [1,2,11,8,9,7,5,0,0,0,6,4] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step169938 : Forces 13 101 12 [1,2,0,8,9,7,5,11,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step350651 : Forces 13 101 14 [1,2,0,8,9,7,5,0,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350652 : Forces 13 101 14 [1,2,13,8,9,7,5,0,11,0,6,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step350653 : Forces 13 101 14 [1,2,0,8,9,7,5,13,11,0,6,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step350654 : Forces 13 101 14 [1,2,0,8,9,7,5,0,11,13,6,4] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step257677 : Forces 13 101 13 [1,2,0,8,9,7,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step350651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350653⟩, True.intro⟩, step350654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169939 : Forces 13 101 12 [1,2,0,8,9,7,5,0,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257677
  decide +kernel

theorem step169940 : Forces 13 101 12 [1,2,0,8,9,7,5,0,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104394 : Forces 13 101 11 [1,2,0,8,9,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169938⟩, step169939⟩, step169940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53396 : Forces 13 101 10 [1,2,0,8,9,7,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104394
  decide +kernel

theorem step169941 : Forces 13 101 12 [1,2,0,8,0,7,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169942 : Forces 13 101 12 [1,2,11,8,0,7,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step350655 : Forces 13 101 14 [1,2,0,8,11,7,5,9,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350656 : Forces 13 101 14 [1,2,13,8,11,7,5,9,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step350657 : Forces 13 101 14 [1,2,0,8,11,7,5,9,13,0,6,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step350658 : Forces 13 101 14 [1,2,0,8,11,7,5,9,0,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257678 : Forces 13 101 13 [1,2,0,8,11,7,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step350655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350657⟩, step350658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169943 : Forces 13 101 12 [1,2,0,8,11,7,5,9,0,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257678
  decide +kernel

theorem step350659 : Forces 13 101 14 [1,2,0,8,0,7,5,9,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350660 : Forces 13 101 14 [1,2,13,8,0,7,5,9,11,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step350661 : Forces 13 101 14 [1,2,0,8,13,7,5,9,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step432547 : Forces 13 101 16 [1,2,0,8,0,7,5,9,11,13,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432548 : Forces 13 101 16 [1,2,15,8,0,7,5,9,11,13,6,4] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step432549 : Forces 13 101 16 [1,2,0,8,15,7,5,9,11,13,6,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step404699 : Forces 13 101 15 [1,2,0,8,0,7,5,9,11,13,6,4] [] Required := by
  refine splitGap ?_ step432547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432548⟩, True.intro⟩, step432549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350662 : Forces 13 101 14 [1,2,0,8,0,7,5,9,11,13,6,4] [] Required := by
  refine advance 6 8 ?_ step404699
  decide +kernel

theorem step257679 : Forces 13 101 13 [1,2,0,8,0,7,5,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step350659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350660⟩, True.intro⟩, step350661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169944 : Forces 13 101 12 [1,2,0,8,0,7,5,9,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257679
  decide +kernel

theorem step169945 : Forces 13 101 12 [1,2,0,8,0,7,5,9,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104395 : Forces 13 101 11 [1,2,0,8,0,7,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169942⟩, True.intro⟩, step169943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169944⟩, step169945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53397 : Forces 13 101 10 [1,2,0,8,0,7,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104395
  decide +kernel

theorem step169946 : Forces 13 101 12 [1,2,0,8,0,7,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169947 : Forces 13 101 12 [1,2,11,8,0,7,5,0,9,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step350663 : Forces 13 101 14 [1,2,0,8,11,7,5,0,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350664 : Forces 13 101 14 [1,2,13,8,11,7,5,0,9,0,6,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step350665 : Forces 13 101 14 [1,2,0,8,11,7,5,13,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350666 : Forces 13 101 14 [1,2,0,8,11,7,5,0,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257680 : Forces 13 101 13 [1,2,0,8,11,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step350663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350665⟩, True.intro⟩, step350666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169948 : Forces 13 101 12 [1,2,0,8,11,7,5,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257680
  decide +kernel

theorem step350667 : Forces 13 101 14 [1,2,0,8,0,7,5,11,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350668 : Forces 13 101 14 [1,2,13,8,0,7,5,11,9,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350669 : Forces 13 101 14 [1,2,0,8,13,7,5,11,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step350670 : Forces 13 101 14 [1,2,0,8,0,7,5,11,9,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257681 : Forces 13 101 13 [1,2,0,8,0,7,5,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step350667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350668⟩, True.intro⟩, step350669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169949 : Forces 13 101 12 [1,2,0,8,0,7,5,11,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257681
  decide +kernel

theorem step350671 : Forces 13 101 14 [1,2,0,8,0,7,5,0,9,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350672 : Forces 13 101 14 [1,2,13,8,0,7,5,0,9,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step350673 : Forces 13 101 14 [1,2,0,8,13,7,5,0,9,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step350674 : Forces 13 101 14 [1,2,0,8,0,7,5,13,9,11,6,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step257682 : Forces 13 101 13 [1,2,0,8,0,7,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step350671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350672⟩, True.intro⟩, step350673⟩, True.intro⟩, True.intro⟩, step350674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169950 : Forces 13 101 12 [1,2,0,8,0,7,5,0,9,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257682
  decide +kernel

theorem step104396 : Forces 13 101 11 [1,2,0,8,0,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169947⟩, True.intro⟩, step169948⟩, True.intro⟩, True.intro⟩, step169949⟩, True.intro⟩, step169950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53398 : Forces 13 101 10 [1,2,0,8,0,7,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104396
  decide +kernel

theorem step169951 : Forces 13 101 12 [1,2,0,8,0,7,5,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169952 : Forces 13 101 12 [1,2,11,8,0,7,5,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step169953 : Forces 13 101 12 [1,2,0,8,11,7,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350675 : Forces 13 101 14 [1,2,0,8,0,7,5,11,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350676 : Forces 13 101 14 [1,2,13,8,0,7,5,11,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404700 : Forces 13 101 15 [1,2,0,8,13,7,5,11,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404701 : Forces 13 101 15 [1,2,14,8,13,7,5,11,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404702 : Forces 13 101 15 [1,2,0,8,13,7,5,11,14,9,6,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step350677 : Forces 13 101 14 [1,2,0,8,13,7,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step404700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404703 : Forces 13 101 15 [1,2,0,8,0,7,5,11,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404704 : Forces 13 101 15 [1,2,14,8,0,7,5,11,13,9,6,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step404705 : Forces 13 101 15 [1,2,0,8,14,7,5,11,13,9,6,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step350678 : Forces 13 101 14 [1,2,0,8,0,7,5,11,13,9,6,4] [] Required := by
  refine splitGap ?_ step404703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404704⟩, True.intro⟩, step404705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257683 : Forces 13 101 13 [1,2,0,8,0,7,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step350675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350676⟩, True.intro⟩, step350677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169954 : Forces 13 101 12 [1,2,0,8,0,7,5,11,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step257683
  decide +kernel

theorem step350679 : Forces 13 101 14 [1,2,0,8,0,7,5,0,11,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350680 : Forces 13 101 14 [1,2,13,8,0,7,5,0,11,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350681 : Forces 13 101 14 [1,2,0,8,13,7,5,0,11,9,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step404706 : Forces 13 101 15 [1,2,0,8,0,7,5,13,11,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404707 : Forces 13 101 15 [1,2,14,8,0,7,5,13,11,9,6,4] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step404708 : Forces 13 101 15 [1,2,0,8,14,7,5,13,11,9,6,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step350682 : Forces 13 101 14 [1,2,0,8,0,7,5,13,11,9,6,4] [] Required := by
  refine splitGap ?_ step404706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404707⟩, True.intro⟩, step404708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257684 : Forces 13 101 13 [1,2,0,8,0,7,5,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step350679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350680⟩, True.intro⟩, step350681⟩, True.intro⟩, True.intro⟩, step350682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169955 : Forces 13 101 12 [1,2,0,8,0,7,5,0,11,9,6,4] [] Required := by
  refine advance 5 7 ?_ step257684
  decide +kernel

theorem step104397 : Forces 13 101 11 [1,2,0,8,0,7,5,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step169951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169952⟩, True.intro⟩, step169953⟩, True.intro⟩, True.intro⟩, step169954⟩, step169955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53399 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104397
  decide +kernel

theorem step23882 : Forces 13 101 9 [1,2,0,8,0,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53395⟩, True.intro⟩, step53396⟩, True.intro⟩, True.intro⟩, step53397⟩, step53398⟩, step53399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53400 : Forces 13 101 10 [1,2,0,0,8,7,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step53401 : Forces 13 101 10 [1,2,9,0,8,7,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169956 : Forces 13 101 12 [1,2,0,9,8,7,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169957 : Forces 13 101 12 [1,2,11,9,8,7,5,0,0,0,6,4] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step169958 : Forces 13 101 12 [1,2,0,9,8,7,5,11,0,0,6,4] [] Required := by
  refine priced 9996 [(370,p 0xcb2625031271693094944a483c718838c2),(741,p 0x195c94a04a4e24418820c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step350683 : Forces 13 101 14 [1,2,0,9,8,7,5,0,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350684 : Forces 13 101 14 [1,2,13,9,8,7,5,0,11,0,6,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step350685 : Forces 13 101 14 [1,2,0,9,8,7,5,13,11,0,6,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step350686 : Forces 13 101 14 [1,2,0,9,8,7,5,0,11,13,6,4] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step257685 : Forces 13 101 13 [1,2,0,9,8,7,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step350683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350685⟩, True.intro⟩, step350686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169959 : Forces 13 101 12 [1,2,0,9,8,7,5,0,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257685
  decide +kernel

theorem step169960 : Forces 13 101 12 [1,2,0,9,8,7,5,0,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104398 : Forces 13 101 11 [1,2,0,9,8,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169958⟩, step169959⟩, step169960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53402 : Forces 13 101 10 [1,2,0,9,8,7,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104398
  decide +kernel

theorem step53403 : Forces 13 101 10 [1,2,0,0,8,7,5,9,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169961 : Forces 13 101 12 [1,2,0,0,8,7,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169962 : Forces 13 101 12 [1,2,11,0,8,7,5,0,9,0,6,4] [] Required := by
  refine priced 2 [(1,p 0x529444841c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step350687 : Forces 13 101 14 [1,2,0,11,8,7,5,0,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350688 : Forces 13 101 14 [1,2,13,11,8,7,5,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step350689 : Forces 13 101 14 [1,2,0,11,8,7,5,13,9,0,6,4] [] Required := by
  refine priced 10005 [(500,p 0x326292314818a38c518528a3c718838c2),(167,p 0x19314918a40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step350690 : Forces 13 101 14 [1,2,0,11,8,7,5,0,9,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step257686 : Forces 13 101 13 [1,2,0,11,8,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step350687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350689⟩, True.intro⟩, step350690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169963 : Forces 13 101 12 [1,2,0,11,8,7,5,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257686
  decide +kernel

theorem step169964 : Forces 13 101 12 [1,2,0,0,8,7,5,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169965 : Forces 13 101 12 [1,2,0,0,8,7,5,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step104399 : Forces 13 101 11 [1,2,0,0,8,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169962⟩, step169963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169964⟩, True.intro⟩, step169965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53404 : Forces 13 101 10 [1,2,0,0,8,7,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104399
  decide +kernel

theorem step53405 : Forces 13 101 10 [1,2,0,0,8,7,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step23883 : Forces 13 101 9 [1,2,0,0,8,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53401⟩, step53402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53403⟩, step53404⟩, step53405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53406 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53407 : Forces 13 101 10 [1,2,9,0,0,7,5,8,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169966 : Forces 13 101 12 [1,2,0,9,0,7,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169967 : Forces 13 101 12 [1,2,11,9,0,7,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step169968 : Forces 13 101 12 [1,2,0,9,11,7,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step404709 : Forces 13 101 15 [1,2,0,9,0,7,5,8,11,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step404710 : Forces 13 101 15 [1,2,14,9,0,7,5,8,11,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step432550 : Forces 13 101 16 [1,2,0,9,14,7,5,8,11,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432551 : Forces 13 101 16 [1,2,15,9,14,7,5,8,11,0,6,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step432552 : Forces 13 101 16 [1,2,0,9,14,7,5,8,11,15,6,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step404711 : Forces 13 101 15 [1,2,0,9,14,7,5,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step432550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404712 : Forces 13 101 15 [1,2,0,9,0,7,5,8,11,14,6,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step350691 : Forces 13 101 14 [1,2,0,9,0,7,5,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step404709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404710⟩, True.intro⟩, step404711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257687 : Forces 13 101 13 [1,2,0,9,0,7,5,8,11,0,6,4] [] Required := by
  refine advance 6 8 ?_ step350691
  decide +kernel

theorem step169969 : Forces 13 101 12 [1,2,0,9,0,7,5,8,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257687
  decide +kernel

theorem step404713 : Forces 13 101 15 [1,2,0,9,0,7,5,8,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404714 : Forces 13 101 15 [1,2,14,9,0,7,5,8,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404715 : Forces 13 101 15 [1,2,0,9,14,7,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step432553 : Forces 13 101 16 [1,2,0,9,0,7,5,8,14,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432554 : Forces 13 101 16 [1,2,15,9,0,7,5,8,14,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432555 : Forces 13 101 16 [1,2,0,9,15,7,5,8,14,11,6,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step404716 : Forces 13 101 15 [1,2,0,9,0,7,5,8,14,11,6,4] [] Required := by
  refine splitGap ?_ step432553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432554⟩, True.intro⟩, step432555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350692 : Forces 13 101 14 [1,2,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step404713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404714⟩, True.intro⟩, step404715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257688 : Forces 13 101 13 [1,2,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step350692
  decide +kernel

theorem step169970 : Forces 13 101 12 [1,2,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257688
  decide +kernel

theorem step104400 : Forces 13 101 11 [1,2,0,9,0,7,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169967⟩, True.intro⟩, step169968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169969⟩, step169970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53408 : Forces 13 101 10 [1,2,0,9,0,7,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104400
  decide +kernel

theorem step53409 : Forces 13 101 10 [1,2,0,0,9,7,5,8,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53410 : Forces 13 101 10 [1,2,0,0,0,7,5,8,9,0,6,4] [] Required := by
  refine priced 33 [(3,p 0x64c524529044f24418820c2),(1,p 0x64c524529044d24418820c2),(1,p 0x3252923cb24418820c2),(1,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step169971 : Forces 13 101 12 [1,2,0,0,0,7,5,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step169972 : Forces 13 101 12 [1,2,11,0,0,7,5,8,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step404717 : Forces 13 101 15 [1,2,0,11,0,7,5,8,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404718 : Forces 13 101 15 [1,2,14,11,0,7,5,8,0,9,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step404719 : Forces 13 101 15 [1,2,0,11,14,7,5,8,0,9,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4a521c318818c2),(6667,p 0x4a52)] ?_
  decide +kernel

theorem step404720 : Forces 13 101 15 [1,2,0,11,0,7,5,8,14,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step350693 : Forces 13 101 14 [1,2,0,11,0,7,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step404717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404718⟩, True.intro⟩, step404719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257689 : Forces 13 101 13 [1,2,0,11,0,7,5,8,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step350693
  decide +kernel

theorem step169973 : Forces 13 101 12 [1,2,0,11,0,7,5,8,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step257689
  decide +kernel

theorem step169974 : Forces 13 101 12 [1,2,0,0,11,7,5,8,0,9,6,4] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step169975 : Forces 13 101 12 [1,2,0,0,0,7,5,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104401 : Forces 13 101 11 [1,2,0,0,0,7,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step169971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169972⟩, step169973⟩, step169974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53411 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104401
  decide +kernel

theorem step23884 : Forces 13 101 9 [1,2,0,0,0,7,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step53406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53407⟩, step53408⟩, step53409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53410⟩, step53411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53412 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53413 : Forces 13 101 10 [1,2,9,0,0,7,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169976 : Forces 13 101 12 [1,2,0,9,0,7,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169977 : Forces 13 101 12 [1,2,11,9,0,7,5,0,8,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step350694 : Forces 13 101 14 [1,2,0,9,11,7,5,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350695 : Forces 13 101 14 [1,2,13,9,11,7,5,0,8,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step350696 : Forces 13 101 14 [1,2,0,9,11,7,5,13,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350697 : Forces 13 101 14 [1,2,0,9,11,7,5,0,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257690 : Forces 13 101 13 [1,2,0,9,11,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350696⟩, True.intro⟩, step350697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169978 : Forces 13 101 12 [1,2,0,9,11,7,5,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257690
  decide +kernel

theorem step350698 : Forces 13 101 14 [1,2,0,9,0,7,5,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350699 : Forces 13 101 14 [1,2,13,9,0,7,5,11,8,0,6,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404721 : Forces 13 101 15 [1,2,0,9,13,7,5,11,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404722 : Forces 13 101 15 [1,2,14,9,13,7,5,11,8,0,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404723 : Forces 13 101 15 [1,2,0,9,13,7,5,11,8,14,6,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step350700 : Forces 13 101 14 [1,2,0,9,13,7,5,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step404721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350701 : Forces 13 101 14 [1,2,0,9,0,7,5,11,8,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257691 : Forces 13 101 13 [1,2,0,9,0,7,5,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step350698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350699⟩, True.intro⟩, step350700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169979 : Forces 13 101 12 [1,2,0,9,0,7,5,11,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257691
  decide +kernel

theorem step350702 : Forces 13 101 14 [1,2,0,9,0,7,5,0,8,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350703 : Forces 13 101 14 [1,2,13,9,0,7,5,0,8,11,6,4] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step350704 : Forces 13 101 14 [1,2,0,9,13,7,5,0,8,11,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step350705 : Forces 13 101 14 [1,2,0,9,0,7,5,13,8,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step257692 : Forces 13 101 13 [1,2,0,9,0,7,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step350702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350703⟩, True.intro⟩, step350704⟩, True.intro⟩, True.intro⟩, step350705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169980 : Forces 13 101 12 [1,2,0,9,0,7,5,0,8,11,6,4] [] Required := by
  refine advance 5 7 ?_ step257692
  decide +kernel

theorem step104402 : Forces 13 101 11 [1,2,0,9,0,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169977⟩, True.intro⟩, step169978⟩, True.intro⟩, True.intro⟩, step169979⟩, True.intro⟩, step169980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53414 : Forces 13 101 10 [1,2,0,9,0,7,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104402
  decide +kernel

theorem step169981 : Forces 13 101 12 [1,2,0,0,9,7,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169982 : Forces 13 101 12 [1,2,11,0,9,7,5,0,8,0,6,4] [] Required := by
  refine priced 2 [(1,p 0x529444841c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step350706 : Forces 13 101 14 [1,2,0,11,9,7,5,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350707 : Forces 13 101 14 [1,2,13,11,9,7,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step350708 : Forces 13 101 14 [1,2,0,11,9,7,5,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step350709 : Forces 13 101 14 [1,2,0,11,9,7,5,0,8,13,6,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step257693 : Forces 13 101 13 [1,2,0,11,9,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350708⟩, True.intro⟩, step350709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169983 : Forces 13 101 12 [1,2,0,11,9,7,5,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step257693
  decide +kernel

theorem step169984 : Forces 13 101 12 [1,2,0,0,9,7,5,11,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169985 : Forces 13 101 12 [1,2,0,0,9,7,5,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104403 : Forces 13 101 11 [1,2,0,0,9,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169982⟩, step169983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169984⟩, True.intro⟩, step169985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53415 : Forces 13 101 10 [1,2,0,0,9,7,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104403
  decide +kernel

theorem step169986 : Forces 13 101 12 [1,2,0,0,0,7,5,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step169987 : Forces 13 101 12 [1,2,11,0,0,7,5,9,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step169988 : Forces 13 101 12 [1,2,0,11,0,7,5,9,8,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step169989 : Forces 13 101 12 [1,2,0,0,11,7,5,9,8,0,6,4] [] Required := by
  refine priced 9996 [(317,p 0xc98a48c520628e314614a2933c718838c2),(635,p 0x19314914a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step169990 : Forces 13 101 12 [1,2,0,0,0,7,5,9,8,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104404 : Forces 13 101 11 [1,2,0,0,0,7,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169987⟩, step169988⟩, step169989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53416 : Forces 13 101 10 [1,2,0,0,0,7,5,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104404
  decide +kernel

theorem step169991 : Forces 13 101 12 [1,2,0,0,0,7,5,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step169992 : Forces 13 101 12 [1,2,11,0,0,7,5,0,8,9,6,4] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step169993 : Forces 13 101 12 [1,2,0,11,0,7,5,0,8,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step169994 : Forces 13 101 12 [1,2,0,0,11,7,5,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169995 : Forces 13 101 12 [1,2,0,0,0,7,5,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104405 : Forces 13 101 11 [1,2,0,0,0,7,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169992⟩, step169993⟩, step169994⟩, True.intro⟩, True.intro⟩, step169995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53417 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104405
  decide +kernel

theorem step23885 : Forces 13 101 9 [1,2,0,0,0,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step53412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53413⟩, step53414⟩, step53415⟩, True.intro⟩, True.intro⟩, step53416⟩, True.intro⟩, step53417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53418 : Forces 13 101 10 [1,2,0,0,0,7,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step53419 : Forces 13 101 10 [1,2,9,0,0,7,5,0,0,8,6,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step169996 : Forces 13 101 12 [1,2,0,9,0,7,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169997 : Forces 13 101 12 [1,2,11,9,0,7,5,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169998 : Forces 13 101 12 [1,2,0,9,11,7,5,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step350710 : Forces 13 101 14 [1,2,0,9,0,7,5,11,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350711 : Forces 13 101 14 [1,2,13,9,0,7,5,11,0,8,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step432556 : Forces 13 101 16 [1,2,0,9,13,7,5,11,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432557 : Forces 13 101 16 [1,2,15,9,13,7,5,11,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432558 : Forces 13 101 16 [1,2,0,9,13,7,5,11,15,8,6,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step404724 : Forces 13 101 15 [1,2,0,9,13,7,5,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step432556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350712 : Forces 13 101 14 [1,2,0,9,13,7,5,11,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404724
  decide +kernel

theorem step432559 : Forces 13 101 16 [1,2,0,9,0,7,5,11,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432560 : Forces 13 101 16 [1,2,15,9,0,7,5,11,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432561 : Forces 13 101 16 [1,2,0,9,15,7,5,11,13,8,6,4] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step404725 : Forces 13 101 15 [1,2,0,9,0,7,5,11,13,8,6,4] [] Required := by
  refine splitGap ?_ step432559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432560⟩, True.intro⟩, step432561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350713 : Forces 13 101 14 [1,2,0,9,0,7,5,11,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404725
  decide +kernel

theorem step257694 : Forces 13 101 13 [1,2,0,9,0,7,5,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step350710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350711⟩, True.intro⟩, step350712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169999 : Forces 13 101 12 [1,2,0,9,0,7,5,11,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step257694
  decide +kernel

theorem step350714 : Forces 13 101 14 [1,2,0,9,0,7,5,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step350715 : Forces 13 101 14 [1,2,13,9,0,7,5,0,11,8,6,4] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step350716 : Forces 13 101 14 [1,2,0,9,13,7,5,0,11,8,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step350717 : Forces 13 101 14 [1,2,0,9,0,7,5,13,11,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step257695 : Forces 13 101 13 [1,2,0,9,0,7,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step350714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350715⟩, True.intro⟩, step350716⟩, True.intro⟩, True.intro⟩, step350717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170000 : Forces 13 101 12 [1,2,0,9,0,7,5,0,11,8,6,4] [] Required := by
  refine advance 5 7 ?_ step257695
  decide +kernel

theorem step104406 : Forces 13 101 11 [1,2,0,9,0,7,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step169996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169997⟩, True.intro⟩, step169998⟩, True.intro⟩, True.intro⟩, step169999⟩, step170000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53420 : Forces 13 101 10 [1,2,0,9,0,7,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104406
  decide +kernel

theorem step53421 : Forces 13 101 10 [1,2,0,0,9,7,5,0,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1344841c2108),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step53422 : Forces 13 101 10 [1,2,0,0,0,7,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step170001 : Forces 13 101 12 [1,2,0,0,0,7,5,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step170002 : Forces 13 101 12 [1,2,11,0,0,7,5,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170003 : Forces 13 101 12 [1,2,0,11,0,7,5,0,9,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step170004 : Forces 13 101 12 [1,2,0,0,11,7,5,0,9,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170005 : Forces 13 101 12 [1,2,0,0,0,7,5,11,9,8,6,4] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step104407 : Forces 13 101 11 [1,2,0,0,0,7,5,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step170001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170002⟩, step170003⟩, step170004⟩, True.intro⟩, True.intro⟩, step170005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53423 : Forces 13 101 10 [1,2,0,0,0,7,5,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104407
  decide +kernel

theorem step23886 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step53418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53419⟩, step53420⟩, step53421⟩, True.intro⟩, True.intro⟩, step53422⟩, step53423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10881 : Forces 13 101 8 [1,2,0,0,0,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23881⟩, step23882⟩, step23883⟩, True.intro⟩, True.intro⟩, step23884⟩, step23885⟩, step23886⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
