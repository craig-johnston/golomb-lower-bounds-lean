import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44101 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44102 : Forces 13 101 9 [2,1,8,0,0,6,7,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154410 : Forces 13 101 11 [2,1,0,8,0,6,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154411 : Forces 13 101 11 [2,1,10,8,0,6,7,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step235897 : Forces 13 101 12 [2,1,0,8,10,6,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235898 : Forces 13 101 12 [2,1,11,8,10,6,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step235899 : Forces 13 101 12 [2,1,0,8,10,6,7,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step235900 : Forces 13 101 12 [2,1,0,8,10,6,7,0,11,0,4,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step331515 : Forces 13 101 13 [2,1,0,8,10,6,7,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331516 : Forces 13 101 13 [2,1,12,8,10,6,7,0,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step428869 : Forces 13 101 15 [2,1,0,8,10,6,7,12,0,11,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428870 : Forces 13 101 15 [2,1,14,8,10,6,7,12,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step428871 : Forces 13 101 15 [2,1,0,8,10,6,7,12,14,11,4,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step395492 : Forces 13 101 14 [2,1,0,8,10,6,7,12,0,11,4,5] [] Required := by
  refine splitGap ?_ step428869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331517 : Forces 13 101 13 [2,1,0,8,10,6,7,12,0,11,4,5] [] Required := by
  refine advance 5 7 ?_ step395492
  decide +kernel

theorem step331518 : Forces 13 101 13 [2,1,0,8,10,6,7,0,12,11,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step235901 : Forces 13 101 12 [2,1,0,8,10,6,7,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step331515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331517⟩, step331518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154412 : Forces 13 101 11 [2,1,0,8,10,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235899⟩, step235900⟩, step235901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235902 : Forces 13 101 12 [2,1,0,8,0,6,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235903 : Forces 13 101 12 [2,1,11,8,0,6,7,10,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step235904 : Forces 13 101 12 [2,1,0,8,11,6,7,10,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step331519 : Forces 13 101 13 [2,1,0,8,0,6,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331520 : Forces 13 101 13 [2,1,12,8,0,6,7,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step331521 : Forces 13 101 13 [2,1,0,8,12,6,7,10,11,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331522 : Forces 13 101 13 [2,1,0,8,0,6,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235905 : Forces 13 101 12 [2,1,0,8,0,6,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331520⟩, True.intro⟩, step331521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331523 : Forces 13 101 13 [2,1,0,8,0,6,7,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331524 : Forces 13 101 13 [2,1,12,8,0,6,7,10,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331525 : Forces 13 101 13 [2,1,0,8,12,6,7,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331526 : Forces 13 101 13 [2,1,0,8,0,6,7,10,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step235906 : Forces 13 101 12 [2,1,0,8,0,6,7,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step331523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331524⟩, True.intro⟩, step331525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154413 : Forces 13 101 11 [2,1,0,8,0,6,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235903⟩, True.intro⟩, step235904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235905⟩, step235906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235907 : Forces 13 101 12 [2,1,0,8,0,6,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235908 : Forces 13 101 12 [2,1,11,8,0,6,7,0,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step235909 : Forces 13 101 12 [2,1,0,8,11,6,7,0,10,0,4,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step331527 : Forces 13 101 13 [2,1,0,8,0,6,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331528 : Forces 13 101 13 [2,1,12,8,0,6,7,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step331529 : Forces 13 101 13 [2,1,0,8,12,6,7,11,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331530 : Forces 13 101 13 [2,1,0,8,0,6,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235910 : Forces 13 101 12 [2,1,0,8,0,6,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331528⟩, True.intro⟩, step331529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235911 : Forces 13 101 12 [2,1,0,8,0,6,7,0,10,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step154414 : Forces 13 101 11 [2,1,0,8,0,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235908⟩, True.intro⟩, step235909⟩, True.intro⟩, True.intro⟩, step235910⟩, True.intro⟩, step235911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235912 : Forces 13 101 12 [2,1,0,8,0,6,7,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step235913 : Forces 13 101 12 [2,1,11,8,0,6,7,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step235914 : Forces 13 101 12 [2,1,0,8,11,6,7,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step331531 : Forces 13 101 13 [2,1,0,8,0,6,7,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331532 : Forces 13 101 13 [2,1,12,8,0,6,7,11,0,10,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331533 : Forces 13 101 13 [2,1,0,8,12,6,7,11,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331534 : Forces 13 101 13 [2,1,0,8,0,6,7,11,12,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step235915 : Forces 13 101 12 [2,1,0,8,0,6,7,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step331531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331532⟩, True.intro⟩, step331533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235916 : Forces 13 101 12 [2,1,0,8,0,6,7,0,11,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step154415 : Forces 13 101 11 [2,1,0,8,0,6,7,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step235912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235913⟩, True.intro⟩, step235914⟩, True.intro⟩, True.intro⟩, step235915⟩, step235916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91187 : Forces 13 101 10 [2,1,0,8,0,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154411⟩, True.intro⟩, step154412⟩, True.intro⟩, True.intro⟩, step154413⟩, step154414⟩, step154415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44103 : Forces 13 101 9 [2,1,0,8,0,6,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91187
  decide +kernel

theorem step154416 : Forces 13 101 11 [2,1,0,0,8,6,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154417 : Forces 13 101 11 [2,1,10,0,8,6,7,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step235917 : Forces 13 101 12 [2,1,0,10,8,6,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235918 : Forces 13 101 12 [2,1,11,10,8,6,7,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step235919 : Forces 13 101 12 [2,1,0,10,8,6,7,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331535 : Forces 13 101 13 [2,1,0,10,8,6,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331536 : Forces 13 101 13 [2,1,12,10,8,6,7,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331537 : Forces 13 101 13 [2,1,0,10,8,6,7,12,11,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331538 : Forces 13 101 13 [2,1,0,10,8,6,7,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235920 : Forces 13 101 12 [2,1,0,10,8,6,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331537⟩, True.intro⟩, step331538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235921 : Forces 13 101 12 [2,1,0,10,8,6,7,0,0,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] ?_
  decide +kernel

theorem step154418 : Forces 13 101 11 [2,1,0,10,8,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235919⟩, step235920⟩, step235921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154419 : Forces 13 101 11 [2,1,0,0,8,6,7,10,0,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a05a4e252612929134618830c2),(476,p 0x32a92940d1c318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235922 : Forces 13 101 12 [2,1,0,0,8,6,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235923 : Forces 13 101 12 [2,1,11,0,8,6,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331539 : Forces 13 101 13 [2,1,0,11,8,6,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331540 : Forces 13 101 13 [2,1,12,11,8,6,7,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331541 : Forces 13 101 13 [2,1,0,11,8,6,7,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step331542 : Forces 13 101 13 [2,1,0,11,8,6,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235924 : Forces 13 101 12 [2,1,0,11,8,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331541⟩, True.intro⟩, step331542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235925 : Forces 13 101 12 [2,1,0,0,8,6,7,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235926 : Forces 13 101 12 [2,1,0,0,8,6,7,0,10,11,4,5] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step154420 : Forces 13 101 11 [2,1,0,0,8,6,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235923⟩, step235924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235925⟩, True.intro⟩, step235926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154421 : Forces 13 101 11 [2,1,0,0,8,6,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91188 : Forces 13 101 10 [2,1,0,0,8,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154417⟩, step154418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154419⟩, step154420⟩, step154421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44104 : Forces 13 101 9 [2,1,0,0,8,6,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91188
  decide +kernel

theorem step154422 : Forces 13 101 11 [2,1,0,0,0,6,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154423 : Forces 13 101 11 [2,1,10,0,0,6,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step235927 : Forces 13 101 12 [2,1,0,10,0,6,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235928 : Forces 13 101 12 [2,1,11,10,0,6,7,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step235929 : Forces 13 101 12 [2,1,0,10,11,6,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step235930 : Forces 13 101 12 [2,1,0,10,0,6,7,8,11,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step235931 : Forces 13 101 12 [2,1,0,10,0,6,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154424 : Forces 13 101 11 [2,1,0,10,0,6,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235928⟩, True.intro⟩, step235929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235930⟩, step235931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154425 : Forces 13 101 11 [2,1,0,0,10,6,7,8,0,0,4,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step154426 : Forces 13 101 11 [2,1,0,0,0,6,7,8,10,0,4,5] [] Required := by
  refine priced 10003 [(556,p 0x64c5245a9044d24418820c2),(1111,p 0x325a9244d24418820c2)] ?_
  decide +kernel

theorem step235932 : Forces 13 101 12 [2,1,0,0,0,6,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step235933 : Forces 13 101 12 [2,1,11,0,0,6,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331543 : Forces 13 101 13 [2,1,0,11,0,6,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331544 : Forces 13 101 13 [2,1,12,11,0,6,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331545 : Forces 13 101 13 [2,1,0,11,12,6,7,8,0,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x264a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step331546 : Forces 13 101 13 [2,1,0,11,0,6,7,8,12,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step235934 : Forces 13 101 12 [2,1,0,11,0,6,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331544⟩, True.intro⟩, step331545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235935 : Forces 13 101 12 [2,1,0,0,11,6,7,8,0,10,4,5] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e2d2612929134618828c2),(1923,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step235936 : Forces 13 101 12 [2,1,0,0,0,6,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154427 : Forces 13 101 11 [2,1,0,0,0,6,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235933⟩, step235934⟩, step235935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91189 : Forces 13 101 10 [2,1,0,0,0,6,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154423⟩, step154424⟩, step154425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154426⟩, step154427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44105 : Forces 13 101 9 [2,1,0,0,0,6,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91189
  decide +kernel

theorem step154428 : Forces 13 101 11 [2,1,0,0,0,6,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154429 : Forces 13 101 11 [2,1,10,0,0,6,7,0,8,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step235937 : Forces 13 101 12 [2,1,0,10,0,6,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235938 : Forces 13 101 12 [2,1,11,10,0,6,7,0,8,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step331547 : Forces 13 101 13 [2,1,0,10,11,6,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331548 : Forces 13 101 13 [2,1,12,10,11,6,7,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331549 : Forces 13 101 13 [2,1,0,10,11,6,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331550 : Forces 13 101 13 [2,1,0,10,11,6,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step235939 : Forces 13 101 12 [2,1,0,10,11,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331549⟩, True.intro⟩, step331550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235940 : Forces 13 101 12 [2,1,0,10,0,6,7,11,8,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step235941 : Forces 13 101 12 [2,1,0,10,0,6,7,0,8,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step154430 : Forces 13 101 11 [2,1,0,10,0,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235938⟩, True.intro⟩, step235939⟩, True.intro⟩, True.intro⟩, step235940⟩, True.intro⟩, step235941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235942 : Forces 13 101 12 [2,1,0,0,10,6,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235943 : Forces 13 101 12 [2,1,11,0,10,6,7,0,8,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step331551 : Forces 13 101 13 [2,1,0,11,10,6,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331552 : Forces 13 101 13 [2,1,12,11,10,6,7,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331553 : Forces 13 101 13 [2,1,0,11,10,6,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331554 : Forces 13 101 13 [2,1,0,11,10,6,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step235944 : Forces 13 101 12 [2,1,0,11,10,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331553⟩, True.intro⟩, step331554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331555 : Forces 13 101 13 [2,1,0,0,10,6,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331556 : Forces 13 101 13 [2,1,12,0,10,6,7,11,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331557 : Forces 13 101 13 [2,1,0,12,10,6,7,11,8,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331558 : Forces 13 101 13 [2,1,0,0,10,6,7,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235945 : Forces 13 101 12 [2,1,0,0,10,6,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331556⟩, step331557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235946 : Forces 13 101 12 [2,1,0,0,10,6,7,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154431 : Forces 13 101 11 [2,1,0,0,10,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235943⟩, step235944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235945⟩, True.intro⟩, step235946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235947 : Forces 13 101 12 [2,1,0,0,0,6,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step235948 : Forces 13 101 12 [2,1,11,0,0,6,7,10,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step235949 : Forces 13 101 12 [2,1,0,11,0,6,7,10,8,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step235950 : Forces 13 101 12 [2,1,0,0,11,6,7,10,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step235951 : Forces 13 101 12 [2,1,0,0,0,6,7,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step154432 : Forces 13 101 11 [2,1,0,0,0,6,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235948⟩, step235949⟩, step235950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154433 : Forces 13 101 11 [2,1,0,0,0,6,7,0,8,10,4,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step91190 : Forces 13 101 10 [2,1,0,0,0,6,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154429⟩, step154430⟩, step154431⟩, True.intro⟩, True.intro⟩, step154432⟩, True.intro⟩, step154433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44106 : Forces 13 101 9 [2,1,0,0,0,6,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91190
  decide +kernel

theorem step44107 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a2420e3491c318818c2),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step19668 : Forces 13 101 8 [2,1,0,0,0,6,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44102⟩, step44103⟩, step44104⟩, True.intro⟩, True.intro⟩, step44105⟩, step44106⟩, step44107⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
