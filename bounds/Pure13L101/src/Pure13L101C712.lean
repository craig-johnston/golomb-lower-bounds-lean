import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120932 : Forces 13 101 11 [1,6,0,0,8,9,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step120933 : Forces 13 101 11 [1,6,10,0,8,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step192722 : Forces 13 101 12 [1,6,0,10,8,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192723 : Forces 13 101 12 [1,6,11,10,8,9,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step281106 : Forces 13 101 13 [1,6,0,10,8,9,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281107 : Forces 13 101 13 [1,6,12,10,8,9,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281108 : Forces 13 101 13 [1,6,0,10,8,9,4,11,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step281109 : Forces 13 101 13 [1,6,0,10,8,9,4,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step192724 : Forces 13 101 12 [1,6,0,10,8,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step281106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281108⟩, step281109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281110 : Forces 13 101 13 [1,6,0,10,8,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281111 : Forces 13 101 13 [1,6,12,10,8,9,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281112 : Forces 13 101 13 [1,6,0,10,8,9,4,12,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step281113 : Forces 13 101 13 [1,6,0,10,8,9,4,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step192725 : Forces 13 101 12 [1,6,0,10,8,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281112⟩, True.intro⟩, step281113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192726 : Forces 13 101 12 [1,6,0,10,8,9,4,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120934 : Forces 13 101 11 [1,6,0,10,8,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192724⟩, step192725⟩, step192726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192727 : Forces 13 101 12 [1,6,0,0,8,9,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192728 : Forces 13 101 12 [1,6,11,0,8,9,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step281114 : Forces 13 101 13 [1,6,0,11,8,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281115 : Forces 13 101 13 [1,6,12,11,8,9,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step435648 : Forces 13 101 16 [1,6,0,11,8,9,4,10,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435649 : Forces 13 101 16 [1,6,15,11,8,9,4,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step435650 : Forces 13 101 16 [1,6,0,11,8,9,4,10,12,15,2,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step411761 : Forces 13 101 15 [1,6,0,11,8,9,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step435648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364289 : Forces 13 101 14 [1,6,0,11,8,9,4,10,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411761
  decide +kernel

theorem step281116 : Forces 13 101 13 [1,6,0,11,8,9,4,10,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364289
  decide +kernel

theorem step281117 : Forces 13 101 13 [1,6,0,11,8,9,4,10,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step192729 : Forces 13 101 12 [1,6,0,11,8,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281116⟩, step281117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192730 : Forces 13 101 12 [1,6,0,0,8,9,4,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step192731 : Forces 13 101 12 [1,6,0,0,8,9,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120935 : Forces 13 101 11 [1,6,0,0,8,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192728⟩, step192729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192730⟩, step192731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192732 : Forces 13 101 12 [1,6,0,0,8,9,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step192733 : Forces 13 101 12 [1,6,11,0,8,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step281118 : Forces 13 101 13 [1,6,0,11,8,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281119 : Forces 13 101 13 [1,6,12,11,8,9,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step411762 : Forces 13 101 15 [1,6,0,11,8,9,4,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411763 : Forces 13 101 15 [1,6,14,11,8,9,4,12,10,0,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step411764 : Forces 13 101 15 [1,6,0,11,8,9,4,12,10,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364290 : Forces 13 101 14 [1,6,0,11,8,9,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281120 : Forces 13 101 13 [1,6,0,11,8,9,4,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364290
  decide +kernel

theorem step281121 : Forces 13 101 13 [1,6,0,11,8,9,4,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step192734 : Forces 13 101 12 [1,6,0,11,8,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281120⟩, True.intro⟩, step281121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192735 : Forces 13 101 12 [1,6,0,0,8,9,4,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step192736 : Forces 13 101 12 [1,6,0,0,8,9,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120936 : Forces 13 101 11 [1,6,0,0,8,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192733⟩, step192734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192735⟩, True.intro⟩, step192736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120937 : Forces 13 101 11 [1,6,0,0,8,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step65869 : Forces 13 101 10 [1,6,0,0,8,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120933⟩, step120934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120935⟩, step120936⟩, step120937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120938 : Forces 13 101 11 [1,6,0,0,8,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step192737 : Forces 13 101 12 [1,6,10,0,8,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step281122 : Forces 13 101 13 [1,6,10,11,8,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281123 : Forces 13 101 13 [1,6,10,11,8,12,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281124 : Forces 13 101 13 [1,6,10,11,8,0,4,9,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281125 : Forces 13 101 13 [1,6,10,11,8,0,4,9,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192738 : Forces 13 101 12 [1,6,10,11,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281123⟩, True.intro⟩, True.intro⟩, step281124⟩, step281125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281126 : Forces 13 101 13 [1,6,10,0,8,11,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step411765 : Forces 13 101 15 [1,6,10,12,8,11,4,9,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step411766 : Forces 13 101 15 [1,6,10,12,8,11,4,9,14,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step411767 : Forces 13 101 15 [1,6,10,12,8,11,4,9,0,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364291 : Forces 13 101 14 [1,6,10,12,8,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step411765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411766⟩, step411767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281127 : Forces 13 101 13 [1,6,10,12,8,11,4,9,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364291
  decide +kernel

theorem step411768 : Forces 13 101 15 [1,6,10,0,8,11,4,9,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411769 : Forces 13 101 15 [1,6,10,14,8,11,4,9,12,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step411770 : Forces 13 101 15 [1,6,10,0,8,11,4,9,12,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364292 : Forces 13 101 14 [1,6,10,0,8,11,4,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step411768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281128 : Forces 13 101 13 [1,6,10,0,8,11,4,9,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364292
  decide +kernel

theorem step281129 : Forces 13 101 13 [1,6,10,0,8,11,4,9,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192739 : Forces 13 101 12 [1,6,10,0,8,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281128⟩, step281129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281130 : Forces 13 101 13 [1,6,10,0,8,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281131 : Forces 13 101 13 [1,6,10,12,8,0,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281132 : Forces 13 101 13 [1,6,10,0,8,12,4,9,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281133 : Forces 13 101 13 [1,6,10,0,8,0,4,9,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192740 : Forces 13 101 12 [1,6,10,0,8,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281131⟩, True.intro⟩, step281132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192741 : Forces 13 101 12 [1,6,10,0,8,0,4,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120939 : Forces 13 101 11 [1,6,10,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192738⟩, True.intro⟩, step192739⟩, True.intro⟩, True.intro⟩, step192740⟩, step192741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192742 : Forces 13 101 12 [1,6,0,10,8,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step192743 : Forces 13 101 12 [1,6,11,10,8,0,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281134 : Forces 13 101 13 [1,6,0,10,8,11,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281135 : Forces 13 101 13 [1,6,12,10,8,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step411771 : Forces 13 101 15 [1,6,0,10,8,11,4,9,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411772 : Forces 13 101 15 [1,6,14,10,8,11,4,9,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411773 : Forces 13 101 15 [1,6,0,10,8,11,4,9,12,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364293 : Forces 13 101 14 [1,6,0,10,8,11,4,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step411771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281136 : Forces 13 101 13 [1,6,0,10,8,11,4,9,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364293
  decide +kernel

theorem step281137 : Forces 13 101 13 [1,6,0,10,8,11,4,9,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step192744 : Forces 13 101 12 [1,6,0,10,8,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281136⟩, step281137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281138 : Forces 13 101 13 [1,6,0,10,8,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281139 : Forces 13 101 13 [1,6,12,10,8,0,4,9,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281140 : Forces 13 101 13 [1,6,0,10,8,12,4,9,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281141 : Forces 13 101 13 [1,6,0,10,8,0,4,9,11,12,2,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step192745 : Forces 13 101 12 [1,6,0,10,8,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281139⟩, True.intro⟩, True.intro⟩, step281140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192746 : Forces 13 101 12 [1,6,0,10,8,0,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120940 : Forces 13 101 11 [1,6,0,10,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192743⟩, True.intro⟩, True.intro⟩, step192744⟩, True.intro⟩, True.intro⟩, step192745⟩, step192746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192747 : Forces 13 101 12 [1,6,0,0,8,10,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192748 : Forces 13 101 12 [1,6,11,0,8,10,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281142 : Forces 13 101 13 [1,6,0,11,8,10,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281143 : Forces 13 101 13 [1,6,12,11,8,10,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step435651 : Forces 13 101 16 [1,6,0,11,8,10,4,9,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435652 : Forces 13 101 16 [1,6,15,11,8,10,4,9,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step435653 : Forces 13 101 16 [1,6,0,11,8,10,4,9,12,15,2,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step411774 : Forces 13 101 15 [1,6,0,11,8,10,4,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step435651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364294 : Forces 13 101 14 [1,6,0,11,8,10,4,9,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411774
  decide +kernel

theorem step281144 : Forces 13 101 13 [1,6,0,11,8,10,4,9,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364294
  decide +kernel

theorem step281145 : Forces 13 101 13 [1,6,0,11,8,10,4,9,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192749 : Forces 13 101 12 [1,6,0,11,8,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281144⟩, step281145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281146 : Forces 13 101 13 [1,6,0,0,8,10,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281147 : Forces 13 101 13 [1,6,12,0,8,10,4,9,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281148 : Forces 13 101 13 [1,6,0,12,8,10,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281149 : Forces 13 101 13 [1,6,0,0,8,10,4,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192750 : Forces 13 101 12 [1,6,0,0,8,10,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281147⟩, step281148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192751 : Forces 13 101 12 [1,6,0,0,8,10,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120941 : Forces 13 101 11 [1,6,0,0,8,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192748⟩, step192749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192750⟩, step192751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192752 : Forces 13 101 12 [1,6,0,0,8,0,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step281150 : Forces 13 101 13 [1,6,11,0,8,0,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281151 : Forces 13 101 13 [1,6,11,12,8,0,4,9,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step411775 : Forces 13 101 15 [1,6,11,0,8,12,4,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411776 : Forces 13 101 15 [1,6,11,14,8,12,4,9,10,0,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step411777 : Forces 13 101 15 [1,6,11,0,8,12,4,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364295 : Forces 13 101 14 [1,6,11,0,8,12,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step411775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281152 : Forces 13 101 13 [1,6,11,0,8,12,4,9,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364295
  decide +kernel

theorem step281153 : Forces 13 101 13 [1,6,11,0,8,0,4,9,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192753 : Forces 13 101 12 [1,6,11,0,8,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step281150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281151⟩, True.intro⟩, step281152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192754 : Forces 13 101 12 [1,6,0,11,8,0,4,9,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step192755 : Forces 13 101 12 [1,6,0,0,8,11,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192756 : Forces 13 101 12 [1,6,0,0,8,0,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120942 : Forces 13 101 11 [1,6,0,0,8,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step192752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192753⟩, step192754⟩, True.intro⟩, step192755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120943 : Forces 13 101 11 [1,6,0,0,8,0,4,9,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step65870 : Forces 13 101 10 [1,6,0,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120939⟩, step120940⟩, True.intro⟩, step120941⟩, True.intro⟩, True.intro⟩, step120942⟩, step120943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120944 : Forces 13 101 11 [1,6,0,0,8,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step192757 : Forces 13 101 12 [1,6,10,0,8,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281154 : Forces 13 101 13 [1,6,10,11,8,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281155 : Forces 13 101 13 [1,6,10,11,8,12,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281156 : Forces 13 101 13 [1,6,10,11,8,0,4,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281157 : Forces 13 101 13 [1,6,10,11,8,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192758 : Forces 13 101 12 [1,6,10,11,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281155⟩, True.intro⟩, step281156⟩, True.intro⟩, step281157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281158 : Forces 13 101 13 [1,6,10,0,8,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364296 : Forces 13 101 14 [1,6,10,12,8,11,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364297 : Forces 13 101 14 [1,6,10,12,8,11,4,13,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step364298 : Forces 13 101 14 [1,6,10,12,8,11,4,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281159 : Forces 13 101 13 [1,6,10,12,8,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364297⟩, True.intro⟩, step364298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281160 : Forces 13 101 13 [1,6,10,0,8,11,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step281161 : Forces 13 101 13 [1,6,10,0,8,11,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192759 : Forces 13 101 12 [1,6,10,0,8,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281160⟩, True.intro⟩, step281161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281162 : Forces 13 101 13 [1,6,10,0,8,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281163 : Forces 13 101 13 [1,6,10,12,8,0,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281164 : Forces 13 101 13 [1,6,10,0,8,12,4,11,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281165 : Forces 13 101 13 [1,6,10,0,8,0,4,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192760 : Forces 13 101 12 [1,6,10,0,8,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281163⟩, True.intro⟩, step281164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192761 : Forces 13 101 12 [1,6,10,0,8,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120945 : Forces 13 101 11 [1,6,10,0,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192758⟩, True.intro⟩, step192759⟩, True.intro⟩, step192760⟩, True.intro⟩, step192761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192762 : Forces 13 101 12 [1,6,0,10,8,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192763 : Forces 13 101 12 [1,6,11,10,8,0,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281166 : Forces 13 101 13 [1,6,0,10,8,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281167 : Forces 13 101 13 [1,6,12,10,8,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step364299 : Forces 13 101 14 [1,6,0,10,8,11,4,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364300 : Forces 13 101 14 [1,6,13,10,8,11,4,12,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364301 : Forces 13 101 14 [1,6,0,10,8,11,4,12,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281168 : Forces 13 101 13 [1,6,0,10,8,11,4,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step364299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281169 : Forces 13 101 13 [1,6,0,10,8,11,4,0,9,12,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step192764 : Forces 13 101 12 [1,6,0,10,8,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281168⟩, True.intro⟩, step281169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281170 : Forces 13 101 13 [1,6,0,10,8,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281171 : Forces 13 101 13 [1,6,12,10,8,0,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281172 : Forces 13 101 13 [1,6,0,10,8,12,4,11,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281173 : Forces 13 101 13 [1,6,0,10,8,0,4,11,9,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step192765 : Forces 13 101 12 [1,6,0,10,8,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281171⟩, True.intro⟩, True.intro⟩, step281172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281174 : Forces 13 101 13 [1,6,0,10,8,0,4,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281175 : Forces 13 101 13 [1,6,12,10,8,0,4,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step281176 : Forces 13 101 13 [1,6,0,10,8,12,4,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281177 : Forces 13 101 13 [1,6,0,10,8,0,4,12,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192766 : Forces 13 101 12 [1,6,0,10,8,0,4,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step281174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281175⟩, True.intro⟩, True.intro⟩, step281176⟩, True.intro⟩, step281177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120946 : Forces 13 101 11 [1,6,0,10,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192763⟩, True.intro⟩, True.intro⟩, step192764⟩, True.intro⟩, step192765⟩, True.intro⟩, step192766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192767 : Forces 13 101 12 [1,6,0,0,8,10,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step192768 : Forces 13 101 12 [1,6,11,0,8,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281178 : Forces 13 101 13 [1,6,0,11,8,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281179 : Forces 13 101 13 [1,6,12,11,8,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step364302 : Forces 13 101 14 [1,6,0,11,8,10,4,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364303 : Forces 13 101 14 [1,6,13,11,8,10,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step364304 : Forces 13 101 14 [1,6,0,11,8,10,4,12,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281180 : Forces 13 101 13 [1,6,0,11,8,10,4,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step364302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281181 : Forces 13 101 13 [1,6,0,11,8,10,4,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192769 : Forces 13 101 12 [1,6,0,11,8,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281180⟩, True.intro⟩, step281181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281182 : Forces 13 101 13 [1,6,0,0,8,10,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281183 : Forces 13 101 13 [1,6,12,0,8,10,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281184 : Forces 13 101 13 [1,6,0,12,8,10,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281185 : Forces 13 101 13 [1,6,0,0,8,10,4,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192770 : Forces 13 101 12 [1,6,0,0,8,10,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281183⟩, step281184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192771 : Forces 13 101 12 [1,6,0,0,8,10,4,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step120947 : Forces 13 101 11 [1,6,0,0,8,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192768⟩, step192769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192770⟩, True.intro⟩, step192771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192772 : Forces 13 101 12 [1,6,0,0,8,0,4,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step281186 : Forces 13 101 13 [1,6,11,0,8,0,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281187 : Forces 13 101 13 [1,6,11,12,8,0,4,10,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step364305 : Forces 13 101 14 [1,6,11,0,8,12,4,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step364306 : Forces 13 101 14 [1,6,11,13,8,12,4,10,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step364307 : Forces 13 101 14 [1,6,11,0,8,12,4,10,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281188 : Forces 13 101 13 [1,6,11,0,8,12,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step364305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281189 : Forces 13 101 13 [1,6,11,0,8,0,4,10,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192773 : Forces 13 101 12 [1,6,11,0,8,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281187⟩, True.intro⟩, step281188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192774 : Forces 13 101 12 [1,6,0,11,8,0,4,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step192775 : Forces 13 101 12 [1,6,0,0,8,11,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192776 : Forces 13 101 12 [1,6,0,0,8,0,4,10,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step120948 : Forces 13 101 11 [1,6,0,0,8,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step192772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192773⟩, step192774⟩, True.intro⟩, step192775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120949 : Forces 13 101 11 [1,6,0,0,8,0,4,0,9,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step65871 : Forces 13 101 10 [1,6,0,0,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120945⟩, step120946⟩, True.intro⟩, step120947⟩, True.intro⟩, step120948⟩, True.intro⟩, step120949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120950 : Forces 13 101 11 [1,6,0,0,8,0,4,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step120951 : Forces 13 101 11 [1,6,10,0,8,0,4,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x32890838f1cc5162106),(3333,p 0x2689083863182108),(1667,p 0x2108)] ?_
  decide +kernel

theorem step281190 : Forces 13 101 13 [1,6,0,10,8,0,4,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281191 : Forces 13 101 13 [1,6,12,10,8,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step364308 : Forces 13 101 14 [1,6,0,10,8,12,4,0,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step364309 : Forces 13 101 14 [1,6,13,10,8,12,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step364310 : Forces 13 101 14 [1,6,0,10,8,12,4,13,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step364311 : Forces 13 101 14 [1,6,0,10,8,12,4,0,13,9,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step281192 : Forces 13 101 13 [1,6,0,10,8,12,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step364308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364310⟩, step364311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364312 : Forces 13 101 14 [1,6,0,10,8,0,4,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435654 : Forces 13 101 16 [1,6,13,10,8,0,4,12,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435655 : Forces 13 101 16 [1,6,13,10,8,15,4,12,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435656 : Forces 13 101 16 [1,6,13,10,8,0,4,12,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step411778 : Forces 13 101 15 [1,6,13,10,8,0,4,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step435654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435655⟩, True.intro⟩, True.intro⟩, step435656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364313 : Forces 13 101 14 [1,6,13,10,8,0,4,12,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411778
  decide +kernel

theorem step364314 : Forces 13 101 14 [1,6,0,10,8,13,4,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435657 : Forces 13 101 16 [1,6,0,10,8,0,4,12,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435658 : Forces 13 101 16 [1,6,15,10,8,0,4,12,13,9,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435659 : Forces 13 101 16 [1,6,0,10,8,15,4,12,13,9,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step411779 : Forces 13 101 15 [1,6,0,10,8,0,4,12,13,9,2,3] [] Required := by
  refine splitGap ?_ step435657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435658⟩, True.intro⟩, True.intro⟩, step435659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364315 : Forces 13 101 14 [1,6,0,10,8,0,4,12,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411779
  decide +kernel

theorem step281193 : Forces 13 101 13 [1,6,0,10,8,0,4,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step364312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364313⟩, True.intro⟩, True.intro⟩, step364314⟩, True.intro⟩, True.intro⟩, step364315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364316 : Forces 13 101 14 [1,6,0,10,8,0,4,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364317 : Forces 13 101 14 [1,6,13,10,8,0,4,0,12,9,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step364318 : Forces 13 101 14 [1,6,0,10,8,13,4,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step435660 : Forces 13 101 16 [1,6,0,10,8,0,4,13,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435661 : Forces 13 101 16 [1,6,15,10,8,0,4,13,12,9,2,3] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step435662 : Forces 13 101 16 [1,6,0,10,8,15,4,13,12,9,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step411780 : Forces 13 101 15 [1,6,0,10,8,0,4,13,12,9,2,3] [] Required := by
  refine splitGap ?_ step435660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435661⟩, True.intro⟩, True.intro⟩, step435662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364319 : Forces 13 101 14 [1,6,0,10,8,0,4,13,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411780
  decide +kernel

theorem step281194 : Forces 13 101 13 [1,6,0,10,8,0,4,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step364316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364317⟩, True.intro⟩, True.intro⟩, step364318⟩, True.intro⟩, step364319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192777 : Forces 13 101 12 [1,6,0,10,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step281190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281191⟩, True.intro⟩, True.intro⟩, step281192⟩, True.intro⟩, step281193⟩, step281194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120952 : Forces 13 101 11 [1,6,0,10,8,0,4,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192777
  decide +kernel

theorem step120953 : Forces 13 101 11 [1,6,0,0,8,10,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120954 : Forces 13 101 11 [1,6,0,0,8,0,4,10,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step120955 : Forces 13 101 11 [1,6,0,0,8,0,4,0,10,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step65872 : Forces 13 101 10 [1,6,0,0,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step120950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120951⟩, step120952⟩, True.intro⟩, step120953⟩, True.intro⟩, step120954⟩, step120955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
