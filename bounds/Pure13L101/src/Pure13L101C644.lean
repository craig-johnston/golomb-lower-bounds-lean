import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119035 : Forces 13 101 11 [1,6,0,4,9,0,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119036 : Forces 13 101 11 [1,6,10,4,9,0,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step189131 : Forces 13 101 12 [1,6,0,4,9,10,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189132 : Forces 13 101 12 [1,6,11,4,9,10,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step189133 : Forces 13 101 12 [1,6,0,4,9,10,8,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276637 : Forces 13 101 13 [1,6,0,4,9,10,8,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276638 : Forces 13 101 13 [1,6,12,4,9,10,8,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step276639 : Forces 13 101 13 [1,6,0,4,9,10,8,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step276640 : Forces 13 101 13 [1,6,0,4,9,10,8,0,11,12,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step189134 : Forces 13 101 12 [1,6,0,4,9,10,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276639⟩, True.intro⟩, step276640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189135 : Forces 13 101 12 [1,6,0,4,9,10,8,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119037 : Forces 13 101 11 [1,6,0,4,9,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189133⟩, step189134⟩, step189135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189136 : Forces 13 101 12 [1,6,0,4,9,0,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189137 : Forces 13 101 12 [1,6,11,4,9,0,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step276641 : Forces 13 101 13 [1,6,0,4,9,11,8,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276642 : Forces 13 101 13 [1,6,12,4,9,11,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step410486 : Forces 13 101 15 [1,6,0,4,9,11,8,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410487 : Forces 13 101 15 [1,6,14,4,9,11,8,10,12,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step410488 : Forces 13 101 15 [1,6,0,4,9,11,8,10,12,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361806 : Forces 13 101 14 [1,6,0,4,9,11,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step410486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276643 : Forces 13 101 13 [1,6,0,4,9,11,8,10,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361806
  decide +kernel

theorem step435026 : Forces 13 101 16 [1,6,0,4,9,11,8,10,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435027 : Forces 13 101 16 [1,6,15,4,9,11,8,10,0,12,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step435028 : Forces 13 101 16 [1,6,0,4,9,11,8,10,15,12,2,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step410489 : Forces 13 101 15 [1,6,0,4,9,11,8,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step435026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361807 : Forces 13 101 14 [1,6,0,4,9,11,8,10,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410489
  decide +kernel

theorem step276644 : Forces 13 101 13 [1,6,0,4,9,11,8,10,0,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361807
  decide +kernel

theorem step189138 : Forces 13 101 12 [1,6,0,4,9,11,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step276641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276643⟩, step276644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276645 : Forces 13 101 13 [1,6,0,4,9,0,8,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276646 : Forces 13 101 13 [1,6,12,4,9,0,8,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step276647 : Forces 13 101 13 [1,6,0,4,9,12,8,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step435029 : Forces 13 101 16 [1,6,0,4,9,0,8,10,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435030 : Forces 13 101 16 [1,6,15,4,9,0,8,10,11,12,2,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step435031 : Forces 13 101 16 [1,6,0,4,9,15,8,10,11,12,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step410490 : Forces 13 101 15 [1,6,0,4,9,0,8,10,11,12,2,3] [] Required := by
  refine splitGap ?_ step435029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435030⟩, True.intro⟩, True.intro⟩, step435031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361808 : Forces 13 101 14 [1,6,0,4,9,0,8,10,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410490
  decide +kernel

theorem step276648 : Forces 13 101 13 [1,6,0,4,9,0,8,10,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361808
  decide +kernel

theorem step189139 : Forces 13 101 12 [1,6,0,4,9,0,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step276645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276646⟩, True.intro⟩, True.intro⟩, step276647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189140 : Forces 13 101 12 [1,6,0,4,9,0,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119038 : Forces 13 101 11 [1,6,0,4,9,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189137⟩, True.intro⟩, True.intro⟩, step189138⟩, True.intro⟩, True.intro⟩, step189139⟩, step189140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189141 : Forces 13 101 12 [1,6,0,4,9,0,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189142 : Forces 13 101 12 [1,6,11,4,9,0,8,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276649 : Forces 13 101 13 [1,6,0,4,9,11,8,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276650 : Forces 13 101 13 [1,6,12,4,9,11,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276651 : Forces 13 101 13 [1,6,0,4,9,11,8,12,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step276652 : Forces 13 101 13 [1,6,0,4,9,11,8,0,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step189143 : Forces 13 101 12 [1,6,0,4,9,11,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step276649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276651⟩, True.intro⟩, step276652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276653 : Forces 13 101 13 [1,6,0,4,9,0,8,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276654 : Forces 13 101 13 [1,6,12,4,9,0,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step276655 : Forces 13 101 13 [1,6,0,4,9,12,8,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step435032 : Forces 13 101 16 [1,6,0,4,9,0,8,11,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435033 : Forces 13 101 16 [1,6,15,4,9,0,8,11,10,12,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435034 : Forces 13 101 16 [1,6,0,4,9,15,8,11,10,12,2,3] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step410491 : Forces 13 101 15 [1,6,0,4,9,0,8,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step435032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435033⟩, True.intro⟩, True.intro⟩, step435034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361809 : Forces 13 101 14 [1,6,0,4,9,0,8,11,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410491
  decide +kernel

theorem step276656 : Forces 13 101 13 [1,6,0,4,9,0,8,11,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361809
  decide +kernel

theorem step189144 : Forces 13 101 12 [1,6,0,4,9,0,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step276653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276654⟩, True.intro⟩, True.intro⟩, step276655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189145 : Forces 13 101 12 [1,6,0,4,9,0,8,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119039 : Forces 13 101 11 [1,6,0,4,9,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189142⟩, True.intro⟩, True.intro⟩, step189143⟩, True.intro⟩, step189144⟩, True.intro⟩, step189145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119040 : Forces 13 101 11 [1,6,0,4,9,0,8,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step64633 : Forces 13 101 10 [1,6,0,4,9,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119036⟩, True.intro⟩, True.intro⟩, step119037⟩, True.intro⟩, step119038⟩, step119039⟩, step119040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119041 : Forces 13 101 11 [1,6,0,4,0,9,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119042 : Forces 13 101 11 [1,6,10,4,0,9,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step189146 : Forces 13 101 12 [1,6,0,4,10,9,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189147 : Forces 13 101 12 [1,6,11,4,10,9,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step189148 : Forces 13 101 12 [1,6,0,4,10,9,8,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276657 : Forces 13 101 13 [1,6,0,4,10,9,8,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276658 : Forces 13 101 13 [1,6,12,4,10,9,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step276659 : Forces 13 101 13 [1,6,0,4,10,9,8,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step276660 : Forces 13 101 13 [1,6,0,4,10,9,8,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189149 : Forces 13 101 12 [1,6,0,4,10,9,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276659⟩, True.intro⟩, step276660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276661 : Forces 13 101 13 [1,6,0,4,10,9,8,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step276662 : Forces 13 101 13 [1,6,12,4,10,9,8,0,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435035 : Forces 13 101 16 [1,6,0,4,10,9,8,12,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435036 : Forces 13 101 16 [1,6,15,4,10,9,8,12,0,11,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step435037 : Forces 13 101 16 [1,6,0,4,10,9,8,12,15,11,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410492 : Forces 13 101 15 [1,6,0,4,10,9,8,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step435035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361810 : Forces 13 101 14 [1,6,0,4,10,9,8,12,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410492
  decide +kernel

theorem step276663 : Forces 13 101 13 [1,6,0,4,10,9,8,12,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361810
  decide +kernel

theorem step276664 : Forces 13 101 13 [1,6,0,4,10,9,8,0,12,11,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step189150 : Forces 13 101 12 [1,6,0,4,10,9,8,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step276661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276663⟩, step276664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119043 : Forces 13 101 11 [1,6,0,4,10,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189148⟩, step189149⟩, step189150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189151 : Forces 13 101 12 [1,6,0,4,0,9,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189152 : Forces 13 101 12 [1,6,11,4,0,9,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step276665 : Forces 13 101 13 [1,6,0,4,11,9,8,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276666 : Forces 13 101 13 [1,6,12,4,11,9,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step361811 : Forces 13 101 14 [1,6,0,4,11,9,8,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361812 : Forces 13 101 14 [1,6,13,4,11,9,8,10,12,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step361813 : Forces 13 101 14 [1,6,0,4,11,9,8,10,12,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step276667 : Forces 13 101 13 [1,6,0,4,11,9,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step361811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276668 : Forces 13 101 13 [1,6,0,4,11,9,8,10,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189153 : Forces 13 101 12 [1,6,0,4,11,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step276665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276667⟩, step276668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276669 : Forces 13 101 13 [1,6,0,4,0,9,8,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276670 : Forces 13 101 13 [1,6,12,4,0,9,8,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step276671 : Forces 13 101 13 [1,6,0,4,12,9,8,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276672 : Forces 13 101 13 [1,6,0,4,0,9,8,10,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189154 : Forces 13 101 12 [1,6,0,4,0,9,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step276669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276670⟩, True.intro⟩, step276671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276673 : Forces 13 101 13 [1,6,0,4,0,9,8,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276674 : Forces 13 101 13 [1,6,12,4,0,9,8,10,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276675 : Forces 13 101 13 [1,6,0,4,12,9,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410493 : Forces 13 101 15 [1,6,0,4,0,9,8,10,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410494 : Forces 13 101 15 [1,6,14,4,0,9,8,10,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410495 : Forces 13 101 15 [1,6,0,4,14,9,8,10,12,11,2,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step361814 : Forces 13 101 14 [1,6,0,4,0,9,8,10,12,11,2,3] [] Required := by
  refine splitGap ?_ step410493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410494⟩, True.intro⟩, step410495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276676 : Forces 13 101 13 [1,6,0,4,0,9,8,10,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361814
  decide +kernel

theorem step189155 : Forces 13 101 12 [1,6,0,4,0,9,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step276673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276674⟩, True.intro⟩, step276675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119044 : Forces 13 101 11 [1,6,0,4,0,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189152⟩, True.intro⟩, step189153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189154⟩, step189155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189156 : Forces 13 101 12 [1,6,0,4,0,9,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189157 : Forces 13 101 12 [1,6,11,4,0,9,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step276677 : Forces 13 101 13 [1,6,0,4,11,9,8,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276678 : Forces 13 101 13 [1,6,12,4,11,9,8,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276679 : Forces 13 101 13 [1,6,0,4,11,9,8,12,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step276680 : Forces 13 101 13 [1,6,0,4,11,9,8,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189158 : Forces 13 101 12 [1,6,0,4,11,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step276677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276679⟩, True.intro⟩, step276680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276681 : Forces 13 101 13 [1,6,0,4,0,9,8,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276682 : Forces 13 101 13 [1,6,12,4,0,9,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step276683 : Forces 13 101 13 [1,6,0,4,12,9,8,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276684 : Forces 13 101 13 [1,6,0,4,0,9,8,11,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189159 : Forces 13 101 12 [1,6,0,4,0,9,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step276681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276682⟩, True.intro⟩, step276683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276685 : Forces 13 101 13 [1,6,0,4,0,9,8,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step276686 : Forces 13 101 13 [1,6,12,4,0,9,8,0,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276687 : Forces 13 101 13 [1,6,0,4,12,9,8,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410496 : Forces 13 101 15 [1,6,0,4,0,9,8,12,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410497 : Forces 13 101 15 [1,6,14,4,0,9,8,12,10,11,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step410498 : Forces 13 101 15 [1,6,0,4,14,9,8,12,10,11,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step361815 : Forces 13 101 14 [1,6,0,4,0,9,8,12,10,11,2,3] [] Required := by
  refine splitGap ?_ step410496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410497⟩, True.intro⟩, step410498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276688 : Forces 13 101 13 [1,6,0,4,0,9,8,12,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361815
  decide +kernel

theorem step189160 : Forces 13 101 12 [1,6,0,4,0,9,8,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step276685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276686⟩, True.intro⟩, step276687⟩, True.intro⟩, True.intro⟩, step276688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119045 : Forces 13 101 11 [1,6,0,4,0,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189157⟩, True.intro⟩, step189158⟩, True.intro⟩, True.intro⟩, step189159⟩, True.intro⟩, step189160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189161 : Forces 13 101 12 [1,6,0,4,0,9,8,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step189162 : Forces 13 101 12 [1,6,11,4,0,9,8,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189163 : Forces 13 101 12 [1,6,0,4,11,9,8,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361816 : Forces 13 101 14 [1,6,0,4,0,9,8,11,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361817 : Forces 13 101 14 [1,6,13,4,0,9,8,11,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step361818 : Forces 13 101 14 [1,6,0,4,13,9,8,11,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step361819 : Forces 13 101 14 [1,6,0,4,0,9,8,11,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276689 : Forces 13 101 13 [1,6,0,4,0,9,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step361816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361817⟩, True.intro⟩, step361818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189164 : Forces 13 101 12 [1,6,0,4,0,9,8,11,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276689
  decide +kernel

theorem step361820 : Forces 13 101 14 [1,6,0,4,0,9,8,0,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step361821 : Forces 13 101 14 [1,6,13,4,0,9,8,0,11,10,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361822 : Forces 13 101 14 [1,6,0,4,13,9,8,0,11,10,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step361823 : Forces 13 101 14 [1,6,0,4,0,9,8,13,11,10,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step276690 : Forces 13 101 13 [1,6,0,4,0,9,8,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step361820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361821⟩, True.intro⟩, step361822⟩, True.intro⟩, True.intro⟩, step361823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189165 : Forces 13 101 12 [1,6,0,4,0,9,8,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276690
  decide +kernel

theorem step119046 : Forces 13 101 11 [1,6,0,4,0,9,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step189161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189162⟩, True.intro⟩, step189163⟩, True.intro⟩, True.intro⟩, step189164⟩, step189165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64634 : Forces 13 101 10 [1,6,0,4,0,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119042⟩, True.intro⟩, step119043⟩, True.intro⟩, True.intro⟩, step119044⟩, step119045⟩, step119046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119047 : Forces 13 101 11 [1,6,0,4,0,0,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119048 : Forces 13 101 11 [1,6,10,4,0,0,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step189166 : Forces 13 101 12 [1,6,0,4,10,0,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189167 : Forces 13 101 12 [1,6,11,4,10,0,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step276691 : Forces 13 101 13 [1,6,0,4,10,11,8,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276692 : Forces 13 101 13 [1,6,12,4,10,11,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276693 : Forces 13 101 13 [1,6,0,4,10,11,8,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276694 : Forces 13 101 13 [1,6,0,4,10,11,8,9,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189168 : Forces 13 101 12 [1,6,0,4,10,11,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step276691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276693⟩, step276694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276695 : Forces 13 101 13 [1,6,0,4,10,0,8,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276696 : Forces 13 101 13 [1,6,12,4,10,0,8,9,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step276697 : Forces 13 101 13 [1,6,0,4,10,12,8,9,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276698 : Forces 13 101 13 [1,6,0,4,10,0,8,9,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189169 : Forces 13 101 12 [1,6,0,4,10,0,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step276695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276696⟩, True.intro⟩, True.intro⟩, step276697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276699 : Forces 13 101 13 [1,6,0,4,10,0,8,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step276700 : Forces 13 101 13 [1,6,12,4,10,0,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435038 : Forces 13 101 16 [1,6,0,4,10,12,8,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435039 : Forces 13 101 16 [1,6,15,4,10,12,8,9,0,11,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step435040 : Forces 13 101 16 [1,6,0,4,10,12,8,9,15,11,2,3] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step410499 : Forces 13 101 15 [1,6,0,4,10,12,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step435038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361824 : Forces 13 101 14 [1,6,0,4,10,12,8,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410499
  decide +kernel

theorem step276701 : Forces 13 101 13 [1,6,0,4,10,12,8,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361824
  decide +kernel

theorem step435041 : Forces 13 101 16 [1,6,0,4,10,0,8,9,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435042 : Forces 13 101 16 [1,6,15,4,10,0,8,9,12,11,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step435043 : Forces 13 101 16 [1,6,0,4,10,15,8,9,12,11,2,3] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step410500 : Forces 13 101 15 [1,6,0,4,10,0,8,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step435041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435042⟩, True.intro⟩, True.intro⟩, step435043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361825 : Forces 13 101 14 [1,6,0,4,10,0,8,9,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410500
  decide +kernel

theorem step276702 : Forces 13 101 13 [1,6,0,4,10,0,8,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361825
  decide +kernel

theorem step189170 : Forces 13 101 12 [1,6,0,4,10,0,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step276699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276700⟩, True.intro⟩, True.intro⟩, step276701⟩, True.intro⟩, True.intro⟩, step276702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119049 : Forces 13 101 11 [1,6,0,4,10,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189167⟩, True.intro⟩, True.intro⟩, step189168⟩, True.intro⟩, True.intro⟩, step189169⟩, step189170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189171 : Forces 13 101 12 [1,6,0,4,0,10,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189172 : Forces 13 101 12 [1,6,11,4,0,10,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step276703 : Forces 13 101 13 [1,6,0,4,11,10,8,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276704 : Forces 13 101 13 [1,6,12,4,11,10,8,9,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step276705 : Forces 13 101 13 [1,6,0,4,11,10,8,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276706 : Forces 13 101 13 [1,6,0,4,11,10,8,9,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189173 : Forces 13 101 12 [1,6,0,4,11,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step276703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276705⟩, step276706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276707 : Forces 13 101 13 [1,6,0,4,0,10,8,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276708 : Forces 13 101 13 [1,6,12,4,0,10,8,9,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step361826 : Forces 13 101 14 [1,6,0,4,12,10,8,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361827 : Forces 13 101 14 [1,6,13,4,12,10,8,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361828 : Forces 13 101 14 [1,6,0,4,12,10,8,9,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step276709 : Forces 13 101 13 [1,6,0,4,12,10,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step361826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276710 : Forces 13 101 13 [1,6,0,4,0,10,8,9,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189174 : Forces 13 101 12 [1,6,0,4,0,10,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step276707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276708⟩, True.intro⟩, step276709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276711 : Forces 13 101 13 [1,6,0,4,0,10,8,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276712 : Forces 13 101 13 [1,6,12,4,0,10,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276713 : Forces 13 101 13 [1,6,0,4,12,10,8,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410501 : Forces 13 101 15 [1,6,0,4,0,10,8,9,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410502 : Forces 13 101 15 [1,6,14,4,0,10,8,9,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410503 : Forces 13 101 15 [1,6,0,4,14,10,8,9,12,11,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step361829 : Forces 13 101 14 [1,6,0,4,0,10,8,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step410501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410502⟩, True.intro⟩, step410503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276714 : Forces 13 101 13 [1,6,0,4,0,10,8,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361829
  decide +kernel

theorem step189175 : Forces 13 101 12 [1,6,0,4,0,10,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step276711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276712⟩, True.intro⟩, step276713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119050 : Forces 13 101 11 [1,6,0,4,0,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189172⟩, True.intro⟩, step189173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189174⟩, step189175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189176 : Forces 13 101 12 [1,6,0,4,0,0,8,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189177 : Forces 13 101 12 [1,6,11,4,0,0,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step276715 : Forces 13 101 13 [1,6,0,4,11,0,8,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276716 : Forces 13 101 13 [1,6,12,4,11,0,8,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step276717 : Forces 13 101 13 [1,6,0,4,11,12,8,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276718 : Forces 13 101 13 [1,6,0,4,11,0,8,9,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189178 : Forces 13 101 12 [1,6,0,4,11,0,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step276715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276716⟩, True.intro⟩, True.intro⟩, step276717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189179 : Forces 13 101 12 [1,6,0,4,0,11,8,9,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step189180 : Forces 13 101 12 [1,6,0,4,0,0,8,9,10,11,2,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step119051 : Forces 13 101 11 [1,6,0,4,0,0,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step189176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189177⟩, True.intro⟩, step189178⟩, step189179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189181 : Forces 13 101 12 [1,6,0,4,0,0,8,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step189182 : Forces 13 101 12 [1,6,11,4,0,0,8,9,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189183 : Forces 13 101 12 [1,6,0,4,11,0,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361830 : Forces 13 101 14 [1,6,0,4,0,11,8,9,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361831 : Forces 13 101 14 [1,6,13,4,0,11,8,9,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step361832 : Forces 13 101 14 [1,6,0,4,13,11,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step361833 : Forces 13 101 14 [1,6,0,4,0,11,8,9,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276719 : Forces 13 101 13 [1,6,0,4,0,11,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step361830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361831⟩, True.intro⟩, step361832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189184 : Forces 13 101 12 [1,6,0,4,0,11,8,9,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276719
  decide +kernel

theorem step361834 : Forces 13 101 14 [1,6,0,4,0,0,8,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step361835 : Forces 13 101 14 [1,6,13,4,0,0,8,9,11,10,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361836 : Forces 13 101 14 [1,6,0,4,13,0,8,9,11,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step361837 : Forces 13 101 14 [1,6,0,4,0,13,8,9,11,10,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step276720 : Forces 13 101 13 [1,6,0,4,0,0,8,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step361834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361835⟩, True.intro⟩, step361836⟩, step361837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189185 : Forces 13 101 12 [1,6,0,4,0,0,8,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276720
  decide +kernel

theorem step119052 : Forces 13 101 11 [1,6,0,4,0,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step189181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189182⟩, True.intro⟩, step189183⟩, step189184⟩, True.intro⟩, True.intro⟩, step189185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64635 : Forces 13 101 10 [1,6,0,4,0,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119048⟩, True.intro⟩, step119049⟩, step119050⟩, True.intro⟩, True.intro⟩, step119051⟩, step119052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119053 : Forces 13 101 11 [1,6,0,4,0,0,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step119054 : Forces 13 101 11 [1,6,10,4,0,0,8,0,9,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step189186 : Forces 13 101 12 [1,6,0,4,10,0,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189187 : Forces 13 101 12 [1,6,11,4,10,0,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step276721 : Forces 13 101 13 [1,6,0,4,10,11,8,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276722 : Forces 13 101 13 [1,6,12,4,10,11,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276723 : Forces 13 101 13 [1,6,0,4,10,11,8,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276724 : Forces 13 101 13 [1,6,0,4,10,11,8,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189188 : Forces 13 101 12 [1,6,0,4,10,11,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step276721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276723⟩, True.intro⟩, step276724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276725 : Forces 13 101 13 [1,6,0,4,10,0,8,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276726 : Forces 13 101 13 [1,6,12,4,10,0,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step276727 : Forces 13 101 13 [1,6,0,4,10,12,8,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276728 : Forces 13 101 13 [1,6,0,4,10,0,8,11,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189189 : Forces 13 101 12 [1,6,0,4,10,0,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step276725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276726⟩, True.intro⟩, True.intro⟩, step276727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276729 : Forces 13 101 13 [1,6,0,4,10,0,8,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step276730 : Forces 13 101 13 [1,6,12,4,10,0,8,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276731 : Forces 13 101 13 [1,6,0,4,10,12,8,0,9,11,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step276732 : Forces 13 101 13 [1,6,0,4,10,0,8,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step189190 : Forces 13 101 12 [1,6,0,4,10,0,8,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step276729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276730⟩, True.intro⟩, True.intro⟩, step276731⟩, True.intro⟩, step276732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119055 : Forces 13 101 11 [1,6,0,4,10,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189187⟩, True.intro⟩, True.intro⟩, step189188⟩, True.intro⟩, step189189⟩, True.intro⟩, step189190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189191 : Forces 13 101 12 [1,6,0,4,0,10,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189192 : Forces 13 101 12 [1,6,11,4,0,10,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step276733 : Forces 13 101 13 [1,6,0,4,11,10,8,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276734 : Forces 13 101 13 [1,6,12,4,11,10,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step276735 : Forces 13 101 13 [1,6,0,4,11,10,8,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step276736 : Forces 13 101 13 [1,6,0,4,11,10,8,0,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step189193 : Forces 13 101 12 [1,6,0,4,11,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step276733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276735⟩, True.intro⟩, step276736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276737 : Forces 13 101 13 [1,6,0,4,0,10,8,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276738 : Forces 13 101 13 [1,6,12,4,0,10,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step361838 : Forces 13 101 14 [1,6,0,4,12,10,8,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361839 : Forces 13 101 14 [1,6,13,4,12,10,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361840 : Forces 13 101 14 [1,6,0,4,12,10,8,11,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step276739 : Forces 13 101 13 [1,6,0,4,12,10,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step361838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361841 : Forces 13 101 14 [1,6,0,4,0,10,8,11,9,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step361842 : Forces 13 101 14 [1,6,13,4,0,10,8,11,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361843 : Forces 13 101 14 [1,6,0,4,13,10,8,11,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step276740 : Forces 13 101 13 [1,6,0,4,0,10,8,11,9,12,2,3] [] Required := by
  refine splitGap ?_ step361841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361842⟩, True.intro⟩, step361843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189194 : Forces 13 101 12 [1,6,0,4,0,10,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step276737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276738⟩, True.intro⟩, step276739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276741 : Forces 13 101 13 [1,6,0,4,0,10,8,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step276742 : Forces 13 101 13 [1,6,12,4,0,10,8,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276743 : Forces 13 101 13 [1,6,0,4,12,10,8,0,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step276744 : Forces 13 101 13 [1,6,0,4,0,10,8,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step189195 : Forces 13 101 12 [1,6,0,4,0,10,8,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step276741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276742⟩, True.intro⟩, step276743⟩, True.intro⟩, True.intro⟩, step276744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119056 : Forces 13 101 11 [1,6,0,4,0,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189192⟩, True.intro⟩, step189193⟩, True.intro⟩, True.intro⟩, step189194⟩, True.intro⟩, step189195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189196 : Forces 13 101 12 [1,6,0,4,0,0,8,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189197 : Forces 13 101 12 [1,6,11,4,0,0,8,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step276745 : Forces 13 101 13 [1,6,0,4,11,0,8,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276746 : Forces 13 101 13 [1,6,12,4,11,0,8,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step276747 : Forces 13 101 13 [1,6,0,4,11,12,8,10,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276748 : Forces 13 101 13 [1,6,0,4,11,0,8,10,9,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step189198 : Forces 13 101 12 [1,6,0,4,11,0,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step276745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276746⟩, True.intro⟩, True.intro⟩, step276747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189199 : Forces 13 101 12 [1,6,0,4,0,11,8,10,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step189200 : Forces 13 101 12 [1,6,0,4,0,0,8,10,9,11,2,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step119057 : Forces 13 101 11 [1,6,0,4,0,0,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step189196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189197⟩, True.intro⟩, step189198⟩, step189199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189201 : Forces 13 101 12 [1,6,0,4,0,0,8,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189202 : Forces 13 101 12 [1,6,11,4,0,0,8,0,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189203 : Forces 13 101 12 [1,6,0,4,11,0,8,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step189204 : Forces 13 101 12 [1,6,0,4,0,11,8,0,9,10,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step189205 : Forces 13 101 12 [1,6,0,4,0,0,8,11,9,10,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119058 : Forces 13 101 11 [1,6,0,4,0,0,8,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step189201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189202⟩, True.intro⟩, step189203⟩, step189204⟩, True.intro⟩, step189205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64636 : Forces 13 101 10 [1,6,0,4,0,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119054⟩, True.intro⟩, step119055⟩, step119056⟩, True.intro⟩, step119057⟩, True.intro⟩, step119058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119059 : Forces 13 101 11 [1,6,0,4,0,0,8,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step119060 : Forces 13 101 11 [1,6,10,4,0,0,8,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119061 : Forces 13 101 11 [1,6,0,4,10,0,8,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step276749 : Forces 13 101 13 [1,6,0,4,0,10,8,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step276750 : Forces 13 101 13 [1,6,12,4,0,10,8,0,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step361844 : Forces 13 101 14 [1,6,0,4,12,10,8,0,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step361845 : Forces 13 101 14 [1,6,13,4,12,10,8,0,0,9,2,3] [] Required := by
  refine priced 3 [(1,p 0xba2420e)] ?_
  decide +kernel

theorem step435044 : Forces 13 101 16 [1,6,0,4,12,10,8,13,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435045 : Forces 13 101 16 [1,6,15,4,12,10,8,13,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step435046 : Forces 13 101 16 [1,6,0,4,12,10,8,13,15,9,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step410504 : Forces 13 101 15 [1,6,0,4,12,10,8,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step435044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361846 : Forces 13 101 14 [1,6,0,4,12,10,8,13,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410504
  decide +kernel

theorem step361847 : Forces 13 101 14 [1,6,0,4,12,10,8,0,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step276751 : Forces 13 101 13 [1,6,0,4,12,10,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step361844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361846⟩, step361847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361848 : Forces 13 101 14 [1,6,0,4,0,10,8,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361849 : Forces 13 101 14 [1,6,13,4,0,10,8,12,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step435047 : Forces 13 101 16 [1,6,0,4,13,10,8,12,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445541 : Forces 13 101 17 [1,6,15,4,13,10,8,12,0,9,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445542 : Forces 13 101 17 [1,6,15,4,13,10,8,12,16,9,2,3] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step435048 : Forces 13 101 16 [1,6,15,4,13,10,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step445541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435049 : Forces 13 101 16 [1,6,0,4,13,10,8,12,15,9,2,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step410505 : Forces 13 101 15 [1,6,0,4,13,10,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step435047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361850 : Forces 13 101 14 [1,6,0,4,13,10,8,12,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410505
  decide +kernel

theorem step435050 : Forces 13 101 16 [1,6,0,4,0,10,8,12,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435051 : Forces 13 101 16 [1,6,15,4,0,10,8,12,13,9,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435052 : Forces 13 101 16 [1,6,0,4,15,10,8,12,13,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step410506 : Forces 13 101 15 [1,6,0,4,0,10,8,12,13,9,2,3] [] Required := by
  refine splitGap ?_ step435050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435051⟩, True.intro⟩, step435052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361851 : Forces 13 101 14 [1,6,0,4,0,10,8,12,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410506
  decide +kernel

theorem step276752 : Forces 13 101 13 [1,6,0,4,0,10,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step361848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361849⟩, True.intro⟩, step361850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361852 : Forces 13 101 14 [1,6,0,4,0,10,8,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step361853 : Forces 13 101 14 [1,6,13,4,0,10,8,0,12,9,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361854 : Forces 13 101 14 [1,6,0,4,13,10,8,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step361855 : Forces 13 101 14 [1,6,0,4,0,10,8,13,12,9,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step276753 : Forces 13 101 13 [1,6,0,4,0,10,8,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step361852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361853⟩, True.intro⟩, step361854⟩, True.intro⟩, True.intro⟩, step361855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189206 : Forces 13 101 12 [1,6,0,4,0,10,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step276749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276750⟩, True.intro⟩, step276751⟩, True.intro⟩, True.intro⟩, step276752⟩, step276753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119062 : Forces 13 101 11 [1,6,0,4,0,10,8,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189206
  decide +kernel

theorem step276754 : Forces 13 101 13 [1,6,0,4,0,0,8,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step276755 : Forces 13 101 13 [1,6,12,4,0,0,8,10,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step361856 : Forces 13 101 14 [1,6,0,4,12,0,8,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361857 : Forces 13 101 14 [1,6,13,4,12,0,8,10,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x1725281e318a),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step435053 : Forces 13 101 16 [1,6,0,4,12,13,8,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435054 : Forces 13 101 16 [1,6,15,4,12,13,8,10,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435055 : Forces 13 101 16 [1,6,0,4,12,13,8,10,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step410507 : Forces 13 101 15 [1,6,0,4,12,13,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361858 : Forces 13 101 14 [1,6,0,4,12,13,8,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410507
  decide +kernel

theorem step435056 : Forces 13 101 16 [1,6,0,4,12,0,8,10,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435057 : Forces 13 101 16 [1,6,15,4,12,0,8,10,13,9,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435058 : Forces 13 101 16 [1,6,0,4,12,15,8,10,13,9,2,3] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step410508 : Forces 13 101 15 [1,6,0,4,12,0,8,10,13,9,2,3] [] Required := by
  refine splitGap ?_ step435056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435057⟩, True.intro⟩, True.intro⟩, step435058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361859 : Forces 13 101 14 [1,6,0,4,12,0,8,10,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410508
  decide +kernel

theorem step276756 : Forces 13 101 13 [1,6,0,4,12,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step361856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361857⟩, True.intro⟩, True.intro⟩, step361858⟩, True.intro⟩, True.intro⟩, step361859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361860 : Forces 13 101 14 [1,6,0,4,0,12,8,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361861 : Forces 13 101 14 [1,6,13,4,0,12,8,10,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step435059 : Forces 13 101 16 [1,6,0,4,13,12,8,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435060 : Forces 13 101 16 [1,6,15,4,13,12,8,10,0,9,2,3] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step435061 : Forces 13 101 16 [1,6,0,4,13,12,8,10,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step410509 : Forces 13 101 15 [1,6,0,4,13,12,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361862 : Forces 13 101 14 [1,6,0,4,13,12,8,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410509
  decide +kernel

theorem step435062 : Forces 13 101 16 [1,6,0,4,0,12,8,10,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435063 : Forces 13 101 16 [1,6,15,4,0,12,8,10,13,9,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435064 : Forces 13 101 16 [1,6,0,4,15,12,8,10,13,9,2,3] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step410510 : Forces 13 101 15 [1,6,0,4,0,12,8,10,13,9,2,3] [] Required := by
  refine splitGap ?_ step435062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435063⟩, True.intro⟩, step435064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361863 : Forces 13 101 14 [1,6,0,4,0,12,8,10,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410510
  decide +kernel

theorem step276757 : Forces 13 101 13 [1,6,0,4,0,12,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step361860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361861⟩, True.intro⟩, step361862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361864 : Forces 13 101 14 [1,6,0,4,0,0,8,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step361865 : Forces 13 101 14 [1,6,13,4,0,0,8,10,12,9,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step435065 : Forces 13 101 16 [1,6,0,4,13,0,8,10,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435066 : Forces 13 101 16 [1,6,15,4,13,0,8,10,12,9,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step435067 : Forces 13 101 16 [1,6,0,4,13,15,8,10,12,9,2,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step410511 : Forces 13 101 15 [1,6,0,4,13,0,8,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step435065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435066⟩, True.intro⟩, True.intro⟩, step435067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361866 : Forces 13 101 14 [1,6,0,4,13,0,8,10,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410511
  decide +kernel

theorem step361867 : Forces 13 101 14 [1,6,0,4,0,13,8,10,12,9,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step276758 : Forces 13 101 13 [1,6,0,4,0,0,8,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step361864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361865⟩, True.intro⟩, step361866⟩, step361867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189207 : Forces 13 101 12 [1,6,0,4,0,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step276754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276755⟩, True.intro⟩, step276756⟩, step276757⟩, True.intro⟩, True.intro⟩, step276758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119063 : Forces 13 101 11 [1,6,0,4,0,0,8,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189207
  decide +kernel

theorem step119064 : Forces 13 101 11 [1,6,0,4,0,0,8,0,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c79a294824418820c2),(5000,p 0x21081a294a)] ?_
  decide +kernel

theorem step64637 : Forces 13 101 10 [1,6,0,4,0,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119060⟩, True.intro⟩, step119061⟩, step119062⟩, True.intro⟩, step119063⟩, step119064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64638 : Forces 13 101 10 [1,6,0,4,0,0,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

end Pure13L101
