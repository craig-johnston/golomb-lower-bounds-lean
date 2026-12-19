import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step141447 : Forces 13 101 11 [1,7,0,5,0,9,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step219073 : Forces 13 101 12 [1,7,10,5,0,9,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step219074 : Forces 13 101 12 [1,7,10,5,11,9,3,0,0,0,4,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step219075 : Forces 13 101 12 [1,7,10,5,0,9,3,11,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step383124 : Forces 13 101 14 [1,7,10,5,0,9,3,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383125 : Forces 13 101 14 [1,7,10,5,13,9,3,0,11,0,4,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step421592 : Forces 13 101 15 [1,7,10,5,0,9,3,13,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step421593 : Forces 13 101 15 [1,7,10,5,14,9,3,13,11,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step421594 : Forces 13 101 15 [1,7,10,5,0,9,3,13,11,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383126 : Forces 13 101 14 [1,7,10,5,0,9,3,13,11,0,4,2] [] Required := by
  refine splitGap ?_ step421592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383127 : Forces 13 101 14 [1,7,10,5,0,9,3,0,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312097 : Forces 13 101 13 [1,7,10,5,0,9,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step383124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383125⟩, True.intro⟩, True.intro⟩, step383126⟩, True.intro⟩, step383127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219076 : Forces 13 101 12 [1,7,10,5,0,9,3,0,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312097
  decide +kernel

theorem step219077 : Forces 13 101 12 [1,7,10,5,0,9,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141448 : Forces 13 101 11 [1,7,10,5,0,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219074⟩, True.intro⟩, True.intro⟩, step219075⟩, step219076⟩, step219077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219078 : Forces 13 101 12 [1,7,0,5,10,9,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step219079 : Forces 13 101 12 [1,7,11,5,10,9,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step383128 : Forces 13 101 14 [1,7,0,5,10,9,3,11,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383129 : Forces 13 101 14 [1,7,13,5,10,9,3,11,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step383130 : Forces 13 101 14 [1,7,0,5,10,9,3,11,13,0,4,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step383131 : Forces 13 101 14 [1,7,0,5,10,9,3,11,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312098 : Forces 13 101 13 [1,7,0,5,10,9,3,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step383128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383130⟩, step383131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219080 : Forces 13 101 12 [1,7,0,5,10,9,3,11,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312098
  decide +kernel

theorem step383132 : Forces 13 101 14 [1,7,0,5,10,9,3,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383133 : Forces 13 101 14 [1,7,13,5,10,9,3,0,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step383134 : Forces 13 101 14 [1,7,0,5,10,9,3,13,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step383135 : Forces 13 101 14 [1,7,0,5,10,9,3,0,11,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312099 : Forces 13 101 13 [1,7,0,5,10,9,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step383132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383134⟩, True.intro⟩, step383135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219081 : Forces 13 101 12 [1,7,0,5,10,9,3,0,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312099
  decide +kernel

theorem step219082 : Forces 13 101 12 [1,7,0,5,10,9,3,0,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141449 : Forces 13 101 11 [1,7,0,5,10,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219080⟩, step219081⟩, step219082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219083 : Forces 13 101 12 [1,7,0,5,0,9,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219084 : Forces 13 101 12 [1,7,11,5,0,9,3,10,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step421595 : Forces 13 101 15 [1,7,0,5,11,9,3,10,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421596 : Forces 13 101 15 [1,7,14,5,11,9,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step439977 : Forces 13 101 16 [1,7,0,5,11,9,3,10,14,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439978 : Forces 13 101 16 [1,7,15,5,11,9,3,10,14,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step439979 : Forces 13 101 16 [1,7,0,5,11,9,3,10,14,15,4,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step421597 : Forces 13 101 15 [1,7,0,5,11,9,3,10,14,0,4,2] [] Required := by
  refine splitGap ?_ step439977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421598 : Forces 13 101 15 [1,7,0,5,11,9,3,10,0,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step383136 : Forces 13 101 14 [1,7,0,5,11,9,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step421595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421597⟩, step421598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312100 : Forces 13 101 13 [1,7,0,5,11,9,3,10,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383136
  decide +kernel

theorem step219085 : Forces 13 101 12 [1,7,0,5,11,9,3,10,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312100
  decide +kernel

theorem step421599 : Forces 13 101 15 [1,7,0,5,0,9,3,10,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421600 : Forces 13 101 15 [1,7,14,5,0,9,3,10,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step439980 : Forces 13 101 16 [1,7,0,5,14,9,3,10,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439981 : Forces 13 101 16 [1,7,15,5,14,9,3,10,11,0,4,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step439982 : Forces 13 101 16 [1,7,0,5,14,9,3,10,11,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step421601 : Forces 13 101 15 [1,7,0,5,14,9,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step439980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439983 : Forces 13 101 16 [1,7,0,5,0,9,3,10,11,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439984 : Forces 13 101 16 [1,7,15,5,0,9,3,10,11,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step439985 : Forces 13 101 16 [1,7,0,5,15,9,3,10,11,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step421602 : Forces 13 101 15 [1,7,0,5,0,9,3,10,11,14,4,2] [] Required := by
  refine splitGap ?_ step439983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439984⟩, True.intro⟩, step439985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383137 : Forces 13 101 14 [1,7,0,5,0,9,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step421599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421600⟩, True.intro⟩, step421601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312101 : Forces 13 101 13 [1,7,0,5,0,9,3,10,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383137
  decide +kernel

theorem step219086 : Forces 13 101 12 [1,7,0,5,0,9,3,10,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312101
  decide +kernel

theorem step421603 : Forces 13 101 15 [1,7,0,5,0,9,3,10,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421604 : Forces 13 101 15 [1,7,14,5,0,9,3,10,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step447515 : Forces 13 101 17 [1,7,0,5,14,9,3,10,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447516 : Forces 13 101 17 [1,7,16,5,14,9,3,10,0,11,4,2] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step447517 : Forces 13 101 17 [1,7,0,5,14,9,3,10,16,11,4,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step439986 : Forces 13 101 16 [1,7,0,5,14,9,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step447515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421605 : Forces 13 101 15 [1,7,0,5,14,9,3,10,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439986
  decide +kernel

theorem step447518 : Forces 13 101 17 [1,7,0,5,0,9,3,10,14,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447519 : Forces 13 101 17 [1,7,16,5,0,9,3,10,14,11,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step447520 : Forces 13 101 17 [1,7,0,5,16,9,3,10,14,11,4,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step439987 : Forces 13 101 16 [1,7,0,5,0,9,3,10,14,11,4,2] [] Required := by
  refine splitGap ?_ step447518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447519⟩, True.intro⟩, step447520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421606 : Forces 13 101 15 [1,7,0,5,0,9,3,10,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439987
  decide +kernel

theorem step383138 : Forces 13 101 14 [1,7,0,5,0,9,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step421603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421604⟩, True.intro⟩, step421605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312102 : Forces 13 101 13 [1,7,0,5,0,9,3,10,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step383138
  decide +kernel

theorem step219087 : Forces 13 101 12 [1,7,0,5,0,9,3,10,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step312102
  decide +kernel

theorem step141450 : Forces 13 101 11 [1,7,0,5,0,9,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219084⟩, True.intro⟩, step219085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219086⟩, step219087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219088 : Forces 13 101 12 [1,7,0,5,0,9,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step383139 : Forces 13 101 14 [1,7,11,5,0,9,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383140 : Forces 13 101 14 [1,7,11,5,13,9,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step383141 : Forces 13 101 14 [1,7,11,5,0,9,3,13,10,0,4,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step383142 : Forces 13 101 14 [1,7,11,5,0,9,3,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312103 : Forces 13 101 13 [1,7,11,5,0,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383140⟩, True.intro⟩, True.intro⟩, step383141⟩, True.intro⟩, step383142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219089 : Forces 13 101 12 [1,7,11,5,0,9,3,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312103
  decide +kernel

theorem step383143 : Forces 13 101 14 [1,7,0,5,11,9,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383144 : Forces 13 101 14 [1,7,13,5,11,9,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step383145 : Forces 13 101 14 [1,7,0,5,11,9,3,13,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step383146 : Forces 13 101 14 [1,7,0,5,11,9,3,0,10,13,4,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step312104 : Forces 13 101 13 [1,7,0,5,11,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383145⟩, True.intro⟩, step383146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219090 : Forces 13 101 12 [1,7,0,5,11,9,3,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312104
  decide +kernel

theorem step383147 : Forces 13 101 14 [1,7,0,5,0,9,3,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383148 : Forces 13 101 14 [1,7,13,5,0,9,3,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step439988 : Forces 13 101 16 [1,7,0,5,13,9,3,11,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439989 : Forces 13 101 16 [1,7,15,5,13,9,3,11,10,0,4,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step439990 : Forces 13 101 16 [1,7,0,5,13,9,3,11,10,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step421607 : Forces 13 101 15 [1,7,0,5,13,9,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step439988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383149 : Forces 13 101 14 [1,7,0,5,13,9,3,11,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step421607
  decide +kernel

theorem step383150 : Forces 13 101 14 [1,7,0,5,0,9,3,11,10,13,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step312105 : Forces 13 101 13 [1,7,0,5,0,9,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step383147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383148⟩, True.intro⟩, step383149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219091 : Forces 13 101 12 [1,7,0,5,0,9,3,11,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312105
  decide +kernel

theorem step383151 : Forces 13 101 14 [1,7,0,5,0,9,3,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step383152 : Forces 13 101 14 [1,7,13,5,0,9,3,0,10,11,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step383153 : Forces 13 101 14 [1,7,0,5,13,9,3,0,10,11,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step383154 : Forces 13 101 14 [1,7,0,5,0,9,3,13,10,11,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step312106 : Forces 13 101 13 [1,7,0,5,0,9,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step383151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383152⟩, True.intro⟩, step383153⟩, True.intro⟩, True.intro⟩, step383154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219092 : Forces 13 101 12 [1,7,0,5,0,9,3,0,10,11,4,2] [] Required := by
  refine advance 5 7 ?_ step312106
  decide +kernel

theorem step141451 : Forces 13 101 11 [1,7,0,5,0,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219089⟩, True.intro⟩, step219090⟩, True.intro⟩, True.intro⟩, step219091⟩, True.intro⟩, step219092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219093 : Forces 13 101 12 [1,7,0,5,0,9,3,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step219094 : Forces 13 101 12 [1,7,11,5,0,9,3,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step219095 : Forces 13 101 12 [1,7,0,5,11,9,3,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219096 : Forces 13 101 12 [1,7,0,5,0,9,3,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step383155 : Forces 13 101 14 [1,7,0,5,0,9,3,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step383156 : Forces 13 101 14 [1,7,13,5,0,9,3,0,11,10,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step383157 : Forces 13 101 14 [1,7,0,5,13,9,3,0,11,10,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step383158 : Forces 13 101 14 [1,7,0,5,0,9,3,13,11,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step312107 : Forces 13 101 13 [1,7,0,5,0,9,3,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step383155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383156⟩, True.intro⟩, step383157⟩, True.intro⟩, True.intro⟩, step383158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219097 : Forces 13 101 12 [1,7,0,5,0,9,3,0,11,10,4,2] [] Required := by
  refine advance 5 7 ?_ step312107
  decide +kernel

theorem step141452 : Forces 13 101 11 [1,7,0,5,0,9,3,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step219093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219094⟩, True.intro⟩, step219095⟩, True.intro⟩, True.intro⟩, step219096⟩, step219097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80851 : Forces 13 101 10 [1,7,0,5,0,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141448⟩, True.intro⟩, step141449⟩, True.intro⟩, True.intro⟩, step141450⟩, step141451⟩, step141452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141453 : Forces 13 101 11 [1,7,0,5,0,0,3,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step141454 : Forces 13 101 11 [1,7,10,5,0,0,3,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step219098 : Forces 13 101 12 [1,7,0,5,10,0,3,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383159 : Forces 13 101 14 [1,7,11,5,10,0,3,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383160 : Forces 13 101 14 [1,7,11,5,10,13,3,9,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step421608 : Forces 13 101 15 [1,7,11,5,10,0,3,9,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421609 : Forces 13 101 15 [1,7,11,5,10,14,3,9,13,0,4,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step421610 : Forces 13 101 15 [1,7,11,5,10,0,3,9,13,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step383161 : Forces 13 101 14 [1,7,11,5,10,0,3,9,13,0,4,2] [] Required := by
  refine splitGap ?_ step421608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383162 : Forces 13 101 14 [1,7,11,5,10,0,3,9,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312108 : Forces 13 101 13 [1,7,11,5,10,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step383159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383160⟩, True.intro⟩, True.intro⟩, step383161⟩, step383162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219099 : Forces 13 101 12 [1,7,11,5,10,0,3,9,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312108
  decide +kernel

theorem step383163 : Forces 13 101 14 [1,7,0,5,10,11,3,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383164 : Forces 13 101 14 [1,7,13,5,10,11,3,9,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step447521 : Forces 13 101 17 [1,7,0,5,10,11,3,9,13,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step447522 : Forces 13 101 17 [1,7,16,5,10,11,3,9,13,0,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447523 : Forces 13 101 17 [1,7,0,5,10,11,3,9,13,16,4,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step439991 : Forces 13 101 16 [1,7,0,5,10,11,3,9,13,0,4,2] [] Required := by
  refine splitGap ?_ step447521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421611 : Forces 13 101 15 [1,7,0,5,10,11,3,9,13,0,4,2] [] Required := by
  refine advance 3 5 ?_ step439991
  decide +kernel

theorem step383165 : Forces 13 101 14 [1,7,0,5,10,11,3,9,13,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421611
  decide +kernel

theorem step447524 : Forces 13 101 17 [1,7,0,5,10,11,3,9,0,13,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447525 : Forces 13 101 17 [1,7,16,5,10,11,3,9,0,13,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447526 : Forces 13 101 17 [1,7,0,5,10,11,3,9,16,13,4,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step439992 : Forces 13 101 16 [1,7,0,5,10,11,3,9,0,13,4,2] [] Required := by
  refine splitGap ?_ step447524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421612 : Forces 13 101 15 [1,7,0,5,10,11,3,9,0,13,4,2] [] Required := by
  refine advance 3 5 ?_ step439992
  decide +kernel

theorem step383166 : Forces 13 101 14 [1,7,0,5,10,11,3,9,0,13,4,2] [] Required := by
  refine advance 5 7 ?_ step421612
  decide +kernel

theorem step312109 : Forces 13 101 13 [1,7,0,5,10,11,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step383163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383165⟩, step383166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219100 : Forces 13 101 12 [1,7,0,5,10,11,3,9,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312109
  decide +kernel

theorem step383167 : Forces 13 101 14 [1,7,0,5,10,0,3,9,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383168 : Forces 13 101 14 [1,7,13,5,10,0,3,9,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step383169 : Forces 13 101 14 [1,7,0,5,10,13,3,9,11,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step383170 : Forces 13 101 14 [1,7,0,5,10,0,3,9,11,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312110 : Forces 13 101 13 [1,7,0,5,10,0,3,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step383167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383168⟩, True.intro⟩, True.intro⟩, step383169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219101 : Forces 13 101 12 [1,7,0,5,10,0,3,9,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312110
  decide +kernel

theorem step219102 : Forces 13 101 12 [1,7,0,5,10,0,3,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141455 : Forces 13 101 11 [1,7,0,5,10,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step219098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219099⟩, True.intro⟩, True.intro⟩, step219100⟩, True.intro⟩, True.intro⟩, step219101⟩, step219102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219103 : Forces 13 101 12 [1,7,0,5,0,10,3,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219104 : Forces 13 101 12 [1,7,11,5,0,10,3,9,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step421613 : Forces 13 101 15 [1,7,0,5,11,10,3,9,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421614 : Forces 13 101 15 [1,7,14,5,11,10,3,9,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step421615 : Forces 13 101 15 [1,7,0,5,11,10,3,9,14,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step439993 : Forces 13 101 16 [1,7,0,5,11,10,3,9,0,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439994 : Forces 13 101 16 [1,7,15,5,11,10,3,9,0,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step439995 : Forces 13 101 16 [1,7,0,5,11,10,3,9,15,14,4,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step421616 : Forces 13 101 15 [1,7,0,5,11,10,3,9,0,14,4,2] [] Required := by
  refine splitGap ?_ step439993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383171 : Forces 13 101 14 [1,7,0,5,11,10,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step421613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421615⟩, step421616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312111 : Forces 13 101 13 [1,7,0,5,11,10,3,9,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383171
  decide +kernel

theorem step219105 : Forces 13 101 12 [1,7,0,5,11,10,3,9,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312111
  decide +kernel

theorem step421617 : Forces 13 101 15 [1,7,0,5,0,10,3,9,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421618 : Forces 13 101 15 [1,7,14,5,0,10,3,9,11,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step439996 : Forces 13 101 16 [1,7,0,5,14,10,3,9,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439997 : Forces 13 101 16 [1,7,15,5,14,10,3,9,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step439998 : Forces 13 101 16 [1,7,0,5,14,10,3,9,11,15,4,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step421619 : Forces 13 101 15 [1,7,0,5,14,10,3,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step439996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421620 : Forces 13 101 15 [1,7,0,5,0,10,3,9,11,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step383172 : Forces 13 101 14 [1,7,0,5,0,10,3,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step421617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421618⟩, True.intro⟩, step421619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312112 : Forces 13 101 13 [1,7,0,5,0,10,3,9,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383172
  decide +kernel

theorem step219106 : Forces 13 101 12 [1,7,0,5,0,10,3,9,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312112
  decide +kernel

theorem step421621 : Forces 13 101 15 [1,7,0,5,0,10,3,9,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421622 : Forces 13 101 15 [1,7,14,5,0,10,3,9,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step447527 : Forces 13 101 17 [1,7,0,5,14,10,3,9,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447528 : Forces 13 101 17 [1,7,16,5,14,10,3,9,0,11,4,2] [] Required := by
  refine collision 0 3 4 6 24 ?_
  decide +kernel

theorem step447529 : Forces 13 101 17 [1,7,0,5,14,10,3,9,16,11,4,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step439999 : Forces 13 101 16 [1,7,0,5,14,10,3,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step447527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421623 : Forces 13 101 15 [1,7,0,5,14,10,3,9,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439999
  decide +kernel

theorem step447530 : Forces 13 101 17 [1,7,0,5,0,10,3,9,14,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447531 : Forces 13 101 17 [1,7,16,5,0,10,3,9,14,11,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step447532 : Forces 13 101 17 [1,7,0,5,16,10,3,9,14,11,4,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step440000 : Forces 13 101 16 [1,7,0,5,0,10,3,9,14,11,4,2] [] Required := by
  refine splitGap ?_ step447530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447531⟩, True.intro⟩, step447532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421624 : Forces 13 101 15 [1,7,0,5,0,10,3,9,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440000
  decide +kernel

theorem step383173 : Forces 13 101 14 [1,7,0,5,0,10,3,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step421621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421622⟩, True.intro⟩, step421623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312113 : Forces 13 101 13 [1,7,0,5,0,10,3,9,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step383173
  decide +kernel

theorem step219107 : Forces 13 101 12 [1,7,0,5,0,10,3,9,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step312113
  decide +kernel

theorem step141456 : Forces 13 101 11 [1,7,0,5,0,10,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step219103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219104⟩, True.intro⟩, step219105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219106⟩, step219107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219108 : Forces 13 101 12 [1,7,0,5,0,0,3,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step219109 : Forces 13 101 12 [1,7,11,5,0,0,3,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step383174 : Forces 13 101 14 [1,7,0,5,11,0,3,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421625 : Forces 13 101 15 [1,7,13,5,11,0,3,9,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421626 : Forces 13 101 15 [1,7,13,5,11,14,3,9,10,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step421627 : Forces 13 101 15 [1,7,13,5,11,0,3,9,10,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step383175 : Forces 13 101 14 [1,7,13,5,11,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step421625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383176 : Forces 13 101 14 [1,7,0,5,11,13,3,9,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step383177 : Forces 13 101 14 [1,7,0,5,11,0,3,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step312114 : Forces 13 101 13 [1,7,0,5,11,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step383174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383175⟩, True.intro⟩, True.intro⟩, step383176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219110 : Forces 13 101 12 [1,7,0,5,11,0,3,9,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312114
  decide +kernel

theorem step383178 : Forces 13 101 14 [1,7,0,5,0,11,3,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step440001 : Forces 13 101 16 [1,7,13,5,0,11,3,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440002 : Forces 13 101 16 [1,7,13,5,15,11,3,9,10,0,4,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step440003 : Forces 13 101 16 [1,7,13,5,0,11,3,9,10,15,4,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step421628 : Forces 13 101 15 [1,7,13,5,0,11,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step440001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383179 : Forces 13 101 14 [1,7,13,5,0,11,3,9,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421628
  decide +kernel

theorem step440004 : Forces 13 101 16 [1,7,0,5,13,11,3,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440005 : Forces 13 101 16 [1,7,15,5,13,11,3,9,10,0,4,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step440006 : Forces 13 101 16 [1,7,0,5,13,11,3,9,10,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step421629 : Forces 13 101 15 [1,7,0,5,13,11,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step440004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383180 : Forces 13 101 14 [1,7,0,5,13,11,3,9,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421629
  decide +kernel

theorem step383181 : Forces 13 101 14 [1,7,0,5,0,11,3,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step312115 : Forces 13 101 13 [1,7,0,5,0,11,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step383178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383179⟩, True.intro⟩, step383180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219111 : Forces 13 101 12 [1,7,0,5,0,11,3,9,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312115
  decide +kernel

theorem step219112 : Forces 13 101 12 [1,7,0,5,0,0,3,9,10,11,4,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step141457 : Forces 13 101 11 [1,7,0,5,0,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step219108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219109⟩, True.intro⟩, step219110⟩, step219111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219113 : Forces 13 101 12 [1,7,0,5,0,0,3,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step219114 : Forces 13 101 12 [1,7,11,5,0,0,3,9,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step219115 : Forces 13 101 12 [1,7,0,5,11,0,3,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219116 : Forces 13 101 12 [1,7,0,5,0,11,3,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219117 : Forces 13 101 12 [1,7,0,5,0,0,3,9,11,10,4,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step141458 : Forces 13 101 11 [1,7,0,5,0,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step219113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219114⟩, True.intro⟩, step219115⟩, step219116⟩, True.intro⟩, True.intro⟩, step219117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80852 : Forces 13 101 10 [1,7,0,5,0,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step141453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141454⟩, True.intro⟩, step141455⟩, step141456⟩, True.intro⟩, True.intro⟩, step141457⟩, step141458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141459 : Forces 13 101 11 [1,7,0,5,0,0,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219118 : Forces 13 101 12 [1,7,10,5,0,0,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step219119 : Forces 13 101 12 [1,7,10,5,11,0,3,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step312116 : Forces 13 101 13 [1,7,10,5,0,11,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312117 : Forces 13 101 13 [1,7,10,5,12,11,3,0,9,0,4,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step312118 : Forces 13 101 13 [1,7,10,5,0,11,3,12,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step312119 : Forces 13 101 13 [1,7,10,5,0,11,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219120 : Forces 13 101 12 [1,7,10,5,0,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312117⟩, True.intro⟩, True.intro⟩, step312118⟩, True.intro⟩, step312119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219121 : Forces 13 101 12 [1,7,10,5,0,0,3,11,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step219122 : Forces 13 101 12 [1,7,10,5,0,0,3,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141460 : Forces 13 101 11 [1,7,10,5,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219119⟩, step219120⟩, True.intro⟩, step219121⟩, True.intro⟩, step219122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219123 : Forces 13 101 12 [1,7,0,5,10,0,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219124 : Forces 13 101 12 [1,7,11,5,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step312120 : Forces 13 101 13 [1,7,0,5,10,11,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312121 : Forces 13 101 13 [1,7,12,5,10,11,3,0,9,0,4,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step312122 : Forces 13 101 13 [1,7,0,5,10,11,3,12,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step312123 : Forces 13 101 13 [1,7,0,5,10,11,3,0,9,12,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step219125 : Forces 13 101 12 [1,7,0,5,10,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312122⟩, True.intro⟩, step312123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312124 : Forces 13 101 13 [1,7,0,5,10,0,3,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312125 : Forces 13 101 13 [1,7,12,5,10,0,3,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step312126 : Forces 13 101 13 [1,7,0,5,10,12,3,11,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312127 : Forces 13 101 13 [1,7,0,5,10,0,3,11,9,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219126 : Forces 13 101 12 [1,7,0,5,10,0,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step312124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312125⟩, True.intro⟩, True.intro⟩, step312126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219127 : Forces 13 101 12 [1,7,0,5,10,0,3,0,9,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141461 : Forces 13 101 11 [1,7,0,5,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219124⟩, True.intro⟩, True.intro⟩, step219125⟩, True.intro⟩, step219126⟩, True.intro⟩, step219127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219128 : Forces 13 101 12 [1,7,0,5,0,10,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step312128 : Forces 13 101 13 [1,7,11,5,0,10,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312129 : Forces 13 101 13 [1,7,11,5,12,10,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312130 : Forces 13 101 13 [1,7,11,5,0,10,3,12,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step312131 : Forces 13 101 13 [1,7,11,5,0,10,3,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219129 : Forces 13 101 12 [1,7,11,5,0,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312129⟩, True.intro⟩, True.intro⟩, step312130⟩, True.intro⟩, step312131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312132 : Forces 13 101 13 [1,7,0,5,11,10,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312133 : Forces 13 101 13 [1,7,12,5,11,10,3,0,9,0,4,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step312134 : Forces 13 101 13 [1,7,0,5,11,10,3,12,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step312135 : Forces 13 101 13 [1,7,0,5,11,10,3,0,9,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219130 : Forces 13 101 12 [1,7,0,5,11,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312134⟩, True.intro⟩, step312135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312136 : Forces 13 101 13 [1,7,0,5,0,10,3,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312137 : Forces 13 101 13 [1,7,12,5,0,10,3,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step440007 : Forces 13 101 16 [1,7,0,5,12,10,3,11,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440008 : Forces 13 101 16 [1,7,15,5,12,10,3,11,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step440009 : Forces 13 101 16 [1,7,0,5,12,10,3,11,9,15,4,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step421630 : Forces 13 101 15 [1,7,0,5,12,10,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step440007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383182 : Forces 13 101 14 [1,7,0,5,12,10,3,11,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step421630
  decide +kernel

theorem step312138 : Forces 13 101 13 [1,7,0,5,12,10,3,11,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383182
  decide +kernel

theorem step312139 : Forces 13 101 13 [1,7,0,5,0,10,3,11,9,12,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step219131 : Forces 13 101 12 [1,7,0,5,0,10,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step312136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312137⟩, True.intro⟩, step312138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312140 : Forces 13 101 13 [1,7,0,5,0,10,3,0,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step312141 : Forces 13 101 13 [1,7,12,5,0,10,3,0,9,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312142 : Forces 13 101 13 [1,7,0,5,12,10,3,0,9,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312143 : Forces 13 101 13 [1,7,0,5,0,10,3,12,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219132 : Forces 13 101 12 [1,7,0,5,0,10,3,0,9,11,4,2] [] Required := by
  refine splitGap ?_ step312140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312141⟩, True.intro⟩, step312142⟩, True.intro⟩, True.intro⟩, step312143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141462 : Forces 13 101 11 [1,7,0,5,0,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219129⟩, True.intro⟩, step219130⟩, True.intro⟩, True.intro⟩, step219131⟩, True.intro⟩, step219132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219133 : Forces 13 101 12 [1,7,0,5,0,0,3,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step219134 : Forces 13 101 12 [1,7,11,5,0,0,3,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312144 : Forces 13 101 13 [1,7,0,5,11,0,3,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312145 : Forces 13 101 13 [1,7,12,5,11,0,3,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step421631 : Forces 13 101 15 [1,7,0,5,11,12,3,10,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421632 : Forces 13 101 15 [1,7,14,5,11,12,3,10,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step421633 : Forces 13 101 15 [1,7,0,5,11,12,3,10,9,14,4,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step383183 : Forces 13 101 14 [1,7,0,5,11,12,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step421631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312146 : Forces 13 101 13 [1,7,0,5,11,12,3,10,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383183
  decide +kernel

theorem step312147 : Forces 13 101 13 [1,7,0,5,11,0,3,10,9,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219135 : Forces 13 101 12 [1,7,0,5,11,0,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step312144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312145⟩, True.intro⟩, True.intro⟩, step312146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312148 : Forces 13 101 13 [1,7,0,5,0,11,3,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312149 : Forces 13 101 13 [1,7,12,5,0,11,3,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step440010 : Forces 13 101 16 [1,7,0,5,12,11,3,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440011 : Forces 13 101 16 [1,7,15,5,12,11,3,10,9,0,4,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step440012 : Forces 13 101 16 [1,7,0,5,12,11,3,10,9,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step421634 : Forces 13 101 15 [1,7,0,5,12,11,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step440010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383184 : Forces 13 101 14 [1,7,0,5,12,11,3,10,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421634
  decide +kernel

theorem step312150 : Forces 13 101 13 [1,7,0,5,12,11,3,10,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383184
  decide +kernel

theorem step312151 : Forces 13 101 13 [1,7,0,5,0,11,3,10,9,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step219136 : Forces 13 101 12 [1,7,0,5,0,11,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step312148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312149⟩, True.intro⟩, step312150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219137 : Forces 13 101 12 [1,7,0,5,0,0,3,10,9,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141463 : Forces 13 101 11 [1,7,0,5,0,0,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step219133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219134⟩, True.intro⟩, step219135⟩, step219136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219138 : Forces 13 101 12 [1,7,0,5,0,0,3,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219139 : Forces 13 101 12 [1,7,11,5,0,0,3,0,9,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step219140 : Forces 13 101 12 [1,7,0,5,11,0,3,0,9,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219141 : Forces 13 101 12 [1,7,0,5,0,11,3,0,9,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219142 : Forces 13 101 12 [1,7,0,5,0,0,3,11,9,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step141464 : Forces 13 101 11 [1,7,0,5,0,0,3,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step219138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219139⟩, True.intro⟩, step219140⟩, step219141⟩, True.intro⟩, step219142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80853 : Forces 13 101 10 [1,7,0,5,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141460⟩, True.intro⟩, step141461⟩, step141462⟩, True.intro⟩, step141463⟩, True.intro⟩, step141464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141465 : Forces 13 101 11 [1,7,0,5,0,0,3,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step141466 : Forces 13 101 11 [1,7,10,5,0,0,3,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step141467 : Forces 13 101 11 [1,7,0,5,10,0,3,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step141468 : Forces 13 101 11 [1,7,0,5,0,10,3,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step141469 : Forces 13 101 11 [1,7,0,5,0,0,3,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step219143 : Forces 13 101 12 [1,7,0,5,0,0,3,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219144 : Forces 13 101 12 [1,7,11,5,0,0,3,0,10,9,4,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step312152 : Forces 13 101 13 [1,7,0,5,11,0,3,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312153 : Forces 13 101 13 [1,7,12,5,11,0,3,0,10,9,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step312154 : Forces 13 101 13 [1,7,0,5,11,12,3,0,10,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312155 : Forces 13 101 13 [1,7,0,5,11,0,3,12,10,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step219145 : Forces 13 101 12 [1,7,0,5,11,0,3,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step312152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312153⟩, True.intro⟩, True.intro⟩, step312154⟩, True.intro⟩, step312155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312156 : Forces 13 101 13 [1,7,0,5,0,11,3,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step312157 : Forces 13 101 13 [1,7,12,5,0,11,3,0,10,9,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step312158 : Forces 13 101 13 [1,7,0,5,12,11,3,0,10,9,4,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step312159 : Forces 13 101 13 [1,7,0,5,0,11,3,12,10,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step219146 : Forces 13 101 12 [1,7,0,5,0,11,3,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step312156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312157⟩, True.intro⟩, step312158⟩, True.intro⟩, True.intro⟩, step312159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219147 : Forces 13 101 12 [1,7,0,5,0,0,3,11,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141470 : Forces 13 101 11 [1,7,0,5,0,0,3,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step219143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219144⟩, True.intro⟩, step219145⟩, step219146⟩, True.intro⟩, step219147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80854 : Forces 13 101 10 [1,7,0,5,0,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step141465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141466⟩, True.intro⟩, step141467⟩, step141468⟩, True.intro⟩, step141469⟩, step141470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
