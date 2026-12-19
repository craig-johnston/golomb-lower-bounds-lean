import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70253 : Forces 13 101 10 [1,3,0,0,0,7,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step70254 : Forces 13 101 10 [1,3,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127745 : Forces 13 101 11 [1,3,0,9,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step127746 : Forces 13 101 11 [1,3,10,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step201975 : Forces 13 101 12 [1,3,0,9,10,7,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201976 : Forces 13 101 12 [1,3,11,9,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step371066 : Forces 13 101 14 [1,3,0,9,10,7,5,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371067 : Forces 13 101 14 [1,3,13,9,10,7,5,11,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415130 : Forces 13 101 15 [1,3,0,9,10,7,5,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415131 : Forces 13 101 15 [1,3,14,9,10,7,5,11,13,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415132 : Forces 13 101 15 [1,3,0,9,10,7,5,11,13,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step371068 : Forces 13 101 14 [1,3,0,9,10,7,5,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step415130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371069 : Forces 13 101 14 [1,3,0,9,10,7,5,11,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292535 : Forces 13 101 13 [1,3,0,9,10,7,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step371066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371068⟩, step371069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201977 : Forces 13 101 12 [1,3,0,9,10,7,5,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292535
  decide +kernel

theorem step371070 : Forces 13 101 14 [1,3,0,9,10,7,5,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371071 : Forces 13 101 14 [1,3,13,9,10,7,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step415133 : Forces 13 101 15 [1,3,0,9,10,7,5,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415134 : Forces 13 101 15 [1,3,14,9,10,7,5,13,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415135 : Forces 13 101 15 [1,3,0,9,10,7,5,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step371072 : Forces 13 101 14 [1,3,0,9,10,7,5,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step415133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371073 : Forces 13 101 14 [1,3,0,9,10,7,5,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292536 : Forces 13 101 13 [1,3,0,9,10,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step371070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371072⟩, True.intro⟩, step371073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201978 : Forces 13 101 12 [1,3,0,9,10,7,5,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292536
  decide +kernel

theorem step201979 : Forces 13 101 12 [1,3,0,9,10,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127747 : Forces 13 101 11 [1,3,0,9,10,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201977⟩, step201978⟩, step201979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201980 : Forces 13 101 12 [1,3,0,9,0,7,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step201981 : Forces 13 101 12 [1,3,11,9,0,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step371074 : Forces 13 101 14 [1,3,0,9,11,7,5,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371075 : Forces 13 101 14 [1,3,13,9,11,7,5,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step371076 : Forces 13 101 14 [1,3,0,9,11,7,5,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step415136 : Forces 13 101 15 [1,3,0,9,11,7,5,10,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415137 : Forces 13 101 15 [1,3,14,9,11,7,5,10,0,13,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step415138 : Forces 13 101 15 [1,3,0,9,11,7,5,10,14,13,6,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step371077 : Forces 13 101 14 [1,3,0,9,11,7,5,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step415136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292537 : Forces 13 101 13 [1,3,0,9,11,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step371074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371076⟩, step371077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201982 : Forces 13 101 12 [1,3,0,9,11,7,5,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292537
  decide +kernel

theorem step371078 : Forces 13 101 14 [1,3,0,9,0,7,5,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371079 : Forces 13 101 14 [1,3,13,9,0,7,5,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step371080 : Forces 13 101 14 [1,3,0,9,13,7,5,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step371081 : Forces 13 101 14 [1,3,0,9,0,7,5,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step292538 : Forces 13 101 13 [1,3,0,9,0,7,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step371078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371079⟩, True.intro⟩, step371080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201983 : Forces 13 101 12 [1,3,0,9,0,7,5,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292538
  decide +kernel

theorem step371082 : Forces 13 101 14 [1,3,0,9,0,7,5,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371083 : Forces 13 101 14 [1,3,13,9,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371084 : Forces 13 101 14 [1,3,0,9,13,7,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step415139 : Forces 13 101 15 [1,3,0,9,0,7,5,10,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415140 : Forces 13 101 15 [1,3,14,9,0,7,5,10,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415141 : Forces 13 101 15 [1,3,0,9,14,7,5,10,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step371085 : Forces 13 101 14 [1,3,0,9,0,7,5,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step415139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415140⟩, True.intro⟩, step415141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292539 : Forces 13 101 13 [1,3,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step371082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371083⟩, True.intro⟩, step371084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201984 : Forces 13 101 12 [1,3,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step292539
  decide +kernel

theorem step127748 : Forces 13 101 11 [1,3,0,9,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step201980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201981⟩, True.intro⟩, step201982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201983⟩, step201984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201985 : Forces 13 101 12 [1,3,0,9,0,7,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step371086 : Forces 13 101 14 [1,3,11,9,0,7,5,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step371087 : Forces 13 101 14 [1,3,11,9,13,7,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step371088 : Forces 13 101 14 [1,3,11,9,0,7,5,13,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step371089 : Forces 13 101 14 [1,3,11,9,0,7,5,0,10,13,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step292540 : Forces 13 101 13 [1,3,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step371086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371087⟩, True.intro⟩, True.intro⟩, step371088⟩, True.intro⟩, step371089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201986 : Forces 13 101 12 [1,3,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292540
  decide +kernel

theorem step371090 : Forces 13 101 14 [1,3,0,9,11,7,5,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step415142 : Forces 13 101 15 [1,3,13,9,11,7,5,0,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step415143 : Forces 13 101 15 [1,3,13,9,11,7,5,14,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415144 : Forces 13 101 15 [1,3,13,9,11,7,5,0,10,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step371091 : Forces 13 101 14 [1,3,13,9,11,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step415142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415143⟩, True.intro⟩, step415144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371092 : Forces 13 101 14 [1,3,0,9,11,7,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step371093 : Forces 13 101 14 [1,3,0,9,11,7,5,0,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step292541 : Forces 13 101 13 [1,3,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step371090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371092⟩, True.intro⟩, step371093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201987 : Forces 13 101 12 [1,3,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292541
  decide +kernel

theorem step371094 : Forces 13 101 14 [1,3,0,9,0,7,5,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371095 : Forces 13 101 14 [1,3,13,9,0,7,5,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step415145 : Forces 13 101 15 [1,3,0,9,13,7,5,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415146 : Forces 13 101 15 [1,3,14,9,13,7,5,11,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step415147 : Forces 13 101 15 [1,3,0,9,13,7,5,11,10,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step371096 : Forces 13 101 14 [1,3,0,9,13,7,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step415145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371097 : Forces 13 101 14 [1,3,0,9,0,7,5,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step292542 : Forces 13 101 13 [1,3,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step371094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371095⟩, True.intro⟩, step371096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201988 : Forces 13 101 12 [1,3,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292542
  decide +kernel

theorem step371098 : Forces 13 101 14 [1,3,0,9,0,7,5,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371099 : Forces 13 101 14 [1,3,13,9,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371100 : Forces 13 101 14 [1,3,0,9,13,7,5,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step415148 : Forces 13 101 15 [1,3,0,9,0,7,5,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415149 : Forces 13 101 15 [1,3,14,9,0,7,5,13,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415150 : Forces 13 101 15 [1,3,0,9,14,7,5,13,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step371101 : Forces 13 101 14 [1,3,0,9,0,7,5,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step415148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415149⟩, True.intro⟩, step415150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292543 : Forces 13 101 13 [1,3,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step371098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371099⟩, True.intro⟩, step371100⟩, True.intro⟩, True.intro⟩, step371101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201989 : Forces 13 101 12 [1,3,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step292543
  decide +kernel

theorem step127749 : Forces 13 101 11 [1,3,0,9,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201986⟩, True.intro⟩, step201987⟩, True.intro⟩, True.intro⟩, step201988⟩, True.intro⟩, step201989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201990 : Forces 13 101 12 [1,3,0,9,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step201991 : Forces 13 101 12 [1,3,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071e2948),(3333,p 0x1344841c294a)] ?_
  decide +kernel

theorem step201992 : Forces 13 101 12 [1,3,0,9,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step201993 : Forces 13 101 12 [1,3,0,9,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step371102 : Forces 13 101 14 [1,3,0,9,0,7,5,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371103 : Forces 13 101 14 [1,3,13,9,0,7,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371104 : Forces 13 101 14 [1,3,0,9,13,7,5,0,11,10,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step371105 : Forces 13 101 14 [1,3,0,9,0,7,5,13,11,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step292544 : Forces 13 101 13 [1,3,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step371102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371103⟩, True.intro⟩, step371104⟩, True.intro⟩, True.intro⟩, step371105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201994 : Forces 13 101 12 [1,3,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step292544
  decide +kernel

theorem step127750 : Forces 13 101 11 [1,3,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step201990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201991⟩, True.intro⟩, step201992⟩, True.intro⟩, True.intro⟩, step201993⟩, step201994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70255 : Forces 13 101 10 [1,3,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127746⟩, True.intro⟩, step127747⟩, True.intro⟩, True.intro⟩, step127748⟩, step127749⟩, step127750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127751 : Forces 13 101 11 [1,3,0,0,9,7,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step127752 : Forces 13 101 11 [1,3,10,0,9,7,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step201995 : Forces 13 101 12 [1,3,0,10,9,7,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201996 : Forces 13 101 12 [1,3,11,10,9,7,5,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step201997 : Forces 13 101 12 [1,3,0,10,9,7,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step371106 : Forces 13 101 14 [1,3,0,10,9,7,5,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371107 : Forces 13 101 14 [1,3,13,10,9,7,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step415151 : Forces 13 101 15 [1,3,0,10,9,7,5,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415152 : Forces 13 101 15 [1,3,14,10,9,7,5,13,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step415153 : Forces 13 101 15 [1,3,0,10,9,7,5,13,11,14,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step371108 : Forces 13 101 14 [1,3,0,10,9,7,5,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step415151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371109 : Forces 13 101 14 [1,3,0,10,9,7,5,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step292545 : Forces 13 101 13 [1,3,0,10,9,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step371106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371108⟩, True.intro⟩, step371109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201998 : Forces 13 101 12 [1,3,0,10,9,7,5,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292545
  decide +kernel

theorem step201999 : Forces 13 101 12 [1,3,0,10,9,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127753 : Forces 13 101 11 [1,3,0,10,9,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201997⟩, step201998⟩, step201999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202000 : Forces 13 101 12 [1,3,0,0,9,7,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202001 : Forces 13 101 12 [1,3,11,0,9,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step371110 : Forces 13 101 14 [1,3,0,11,9,7,5,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371111 : Forces 13 101 14 [1,3,13,11,9,7,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step415154 : Forces 13 101 15 [1,3,0,11,9,7,5,10,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415155 : Forces 13 101 15 [1,3,14,11,9,7,5,10,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step415156 : Forces 13 101 15 [1,3,0,11,9,7,5,10,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step371112 : Forces 13 101 14 [1,3,0,11,9,7,5,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step415154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371113 : Forces 13 101 14 [1,3,0,11,9,7,5,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step292546 : Forces 13 101 13 [1,3,0,11,9,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step371110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371112⟩, step371113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202002 : Forces 13 101 12 [1,3,0,11,9,7,5,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292546
  decide +kernel

theorem step202003 : Forces 13 101 12 [1,3,0,0,9,7,5,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step202004 : Forces 13 101 12 [1,3,0,0,9,7,5,10,0,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step127754 : Forces 13 101 11 [1,3,0,0,9,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step202000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202001⟩, step202002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202003⟩, step202004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202005 : Forces 13 101 12 [1,3,0,0,9,7,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step202006 : Forces 13 101 12 [1,3,11,0,9,7,5,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step371114 : Forces 13 101 14 [1,3,0,11,9,7,5,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371115 : Forces 13 101 14 [1,3,13,11,9,7,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step415157 : Forces 13 101 15 [1,3,0,11,9,7,5,13,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415158 : Forces 13 101 15 [1,3,14,11,9,7,5,13,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step415159 : Forces 13 101 15 [1,3,0,11,9,7,5,13,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step371116 : Forces 13 101 14 [1,3,0,11,9,7,5,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step415157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371117 : Forces 13 101 14 [1,3,0,11,9,7,5,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step292547 : Forces 13 101 13 [1,3,0,11,9,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step371114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371116⟩, True.intro⟩, step371117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202007 : Forces 13 101 12 [1,3,0,11,9,7,5,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292547
  decide +kernel

theorem step202008 : Forces 13 101 12 [1,3,0,0,9,7,5,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step202009 : Forces 13 101 12 [1,3,0,0,9,7,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step127755 : Forces 13 101 11 [1,3,0,0,9,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step202005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202006⟩, step202007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202008⟩, True.intro⟩, step202009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127756 : Forces 13 101 11 [1,3,0,0,9,7,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70256 : Forces 13 101 10 [1,3,0,0,9,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127752⟩, step127753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127754⟩, step127755⟩, step127756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127757 : Forces 13 101 11 [1,3,0,0,0,7,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step127758 : Forces 13 101 11 [1,3,10,0,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step202010 : Forces 13 101 12 [1,3,0,10,0,7,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202011 : Forces 13 101 12 [1,3,11,10,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202012 : Forces 13 101 12 [1,3,0,10,11,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371118 : Forces 13 101 14 [1,3,0,10,0,7,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step436826 : Forces 13 101 16 [1,3,13,10,0,7,5,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436827 : Forces 13 101 16 [1,3,13,10,15,7,5,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step436828 : Forces 13 101 16 [1,3,13,10,0,7,5,9,11,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step415160 : Forces 13 101 15 [1,3,13,10,0,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step436826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371119 : Forces 13 101 14 [1,3,13,10,0,7,5,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step415160
  decide +kernel

theorem step371120 : Forces 13 101 14 [1,3,0,10,13,7,5,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step371121 : Forces 13 101 14 [1,3,0,10,0,7,5,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292548 : Forces 13 101 13 [1,3,0,10,0,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step371118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371119⟩, True.intro⟩, step371120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202013 : Forces 13 101 12 [1,3,0,10,0,7,5,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292548
  decide +kernel

theorem step371122 : Forces 13 101 14 [1,3,0,10,0,7,5,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371123 : Forces 13 101 14 [1,3,13,10,0,7,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step436829 : Forces 13 101 16 [1,3,0,10,13,7,5,9,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436830 : Forces 13 101 16 [1,3,15,10,13,7,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436831 : Forces 13 101 16 [1,3,0,10,13,7,5,9,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step415161 : Forces 13 101 15 [1,3,0,10,13,7,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step436829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371124 : Forces 13 101 14 [1,3,0,10,13,7,5,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step415161
  decide +kernel

theorem step436832 : Forces 13 101 16 [1,3,0,10,0,7,5,9,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436833 : Forces 13 101 16 [1,3,15,10,0,7,5,9,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436834 : Forces 13 101 16 [1,3,0,10,15,7,5,9,13,11,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step415162 : Forces 13 101 15 [1,3,0,10,0,7,5,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step436832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436833⟩, True.intro⟩, step436834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371125 : Forces 13 101 14 [1,3,0,10,0,7,5,9,13,11,6,2] [] Required := by
  refine advance 6 8 ?_ step415162
  decide +kernel

theorem step292549 : Forces 13 101 13 [1,3,0,10,0,7,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step371122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371123⟩, True.intro⟩, step371124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202014 : Forces 13 101 12 [1,3,0,10,0,7,5,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step292549
  decide +kernel

theorem step127759 : Forces 13 101 11 [1,3,0,10,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step202010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202011⟩, True.intro⟩, step202012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202013⟩, step202014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202015 : Forces 13 101 12 [1,3,0,0,10,7,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202016 : Forces 13 101 12 [1,3,11,0,10,7,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202017 : Forces 13 101 12 [1,3,0,11,10,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371126 : Forces 13 101 14 [1,3,0,0,10,7,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371127 : Forces 13 101 14 [1,3,13,0,10,7,5,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step436835 : Forces 13 101 16 [1,3,0,13,10,7,5,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436836 : Forces 13 101 16 [1,3,15,13,10,7,5,9,11,0,6,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step436837 : Forces 13 101 16 [1,3,0,13,10,7,5,9,11,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step415163 : Forces 13 101 15 [1,3,0,13,10,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step436835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371128 : Forces 13 101 14 [1,3,0,13,10,7,5,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step415163
  decide +kernel

theorem step371129 : Forces 13 101 14 [1,3,0,0,10,7,5,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292550 : Forces 13 101 13 [1,3,0,0,10,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step371126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371127⟩, step371128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202018 : Forces 13 101 12 [1,3,0,0,10,7,5,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292550
  decide +kernel

theorem step202019 : Forces 13 101 12 [1,3,0,0,10,7,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127760 : Forces 13 101 11 [1,3,0,0,10,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step202015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202016⟩, step202017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202018⟩, step202019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202020 : Forces 13 101 12 [1,3,0,0,0,7,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202021 : Forces 13 101 12 [1,3,11,0,0,7,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step371130 : Forces 13 101 14 [1,3,0,11,0,7,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371131 : Forces 13 101 14 [1,3,13,11,0,7,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step371132 : Forces 13 101 14 [1,3,0,11,13,7,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step371133 : Forces 13 101 14 [1,3,0,11,0,7,5,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292551 : Forces 13 101 13 [1,3,0,11,0,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step371130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371131⟩, True.intro⟩, step371132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202022 : Forces 13 101 12 [1,3,0,11,0,7,5,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292551
  decide +kernel

theorem step371134 : Forces 13 101 14 [1,3,0,0,11,7,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371135 : Forces 13 101 14 [1,3,13,0,11,7,5,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step371136 : Forces 13 101 14 [1,3,0,13,11,7,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step371137 : Forces 13 101 14 [1,3,0,0,11,7,5,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292552 : Forces 13 101 13 [1,3,0,0,11,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step371134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371135⟩, step371136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202023 : Forces 13 101 12 [1,3,0,0,11,7,5,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292552
  decide +kernel

theorem step202024 : Forces 13 101 12 [1,3,0,0,0,7,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127761 : Forces 13 101 11 [1,3,0,0,0,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step202020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202021⟩, step202022⟩, step202023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202025 : Forces 13 101 12 [1,3,0,0,0,7,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step202026 : Forces 13 101 12 [1,3,11,0,0,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step371138 : Forces 13 101 14 [1,3,0,11,0,7,5,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371139 : Forces 13 101 14 [1,3,13,11,0,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436838 : Forces 13 101 16 [1,3,0,11,13,7,5,9,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436839 : Forces 13 101 16 [1,3,15,11,13,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436840 : Forces 13 101 16 [1,3,0,11,13,7,5,9,15,10,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step415164 : Forces 13 101 15 [1,3,0,11,13,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step436838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371140 : Forces 13 101 14 [1,3,0,11,13,7,5,9,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step415164
  decide +kernel

theorem step436841 : Forces 13 101 16 [1,3,0,11,0,7,5,9,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436842 : Forces 13 101 16 [1,3,15,11,0,7,5,9,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436843 : Forces 13 101 16 [1,3,0,11,15,7,5,9,13,10,6,2] [] Required := by
  refine collision 3 7 7 11 38 ?_
  decide +kernel

theorem step415165 : Forces 13 101 15 [1,3,0,11,0,7,5,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step436841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436842⟩, True.intro⟩, step436843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371141 : Forces 13 101 14 [1,3,0,11,0,7,5,9,13,10,6,2] [] Required := by
  refine advance 6 8 ?_ step415165
  decide +kernel

theorem step292553 : Forces 13 101 13 [1,3,0,11,0,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step371138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371139⟩, True.intro⟩, step371140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202027 : Forces 13 101 12 [1,3,0,11,0,7,5,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step292553
  decide +kernel

theorem step202028 : Forces 13 101 12 [1,3,0,0,11,7,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step202029 : Forces 13 101 12 [1,3,0,0,0,7,5,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step127762 : Forces 13 101 11 [1,3,0,0,0,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step202025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202026⟩, step202027⟩, step202028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70257 : Forces 13 101 10 [1,3,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step127757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127758⟩, step127759⟩, step127760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127761⟩, step127762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127763 : Forces 13 101 11 [1,3,0,0,0,7,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127764 : Forces 13 101 11 [1,3,10,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step202030 : Forces 13 101 12 [1,3,0,10,0,7,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step371142 : Forces 13 101 14 [1,3,11,10,0,7,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step371143 : Forces 13 101 14 [1,3,11,10,13,7,5,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step371144 : Forces 13 101 14 [1,3,11,10,0,7,5,13,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step371145 : Forces 13 101 14 [1,3,11,10,0,7,5,0,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step292554 : Forces 13 101 13 [1,3,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step371142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371143⟩, True.intro⟩, True.intro⟩, step371144⟩, True.intro⟩, step371145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202031 : Forces 13 101 12 [1,3,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292554
  decide +kernel

theorem step371146 : Forces 13 101 14 [1,3,0,10,11,7,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371147 : Forces 13 101 14 [1,3,13,10,11,7,5,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step371148 : Forces 13 101 14 [1,3,0,10,11,7,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step371149 : Forces 13 101 14 [1,3,0,10,11,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292555 : Forces 13 101 13 [1,3,0,10,11,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step371146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371148⟩, True.intro⟩, step371149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202032 : Forces 13 101 12 [1,3,0,10,11,7,5,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292555
  decide +kernel

theorem step371150 : Forces 13 101 14 [1,3,0,10,0,7,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371151 : Forces 13 101 14 [1,3,13,10,0,7,5,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371152 : Forces 13 101 14 [1,3,0,10,13,7,5,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step415166 : Forces 13 101 15 [1,3,0,10,0,7,5,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415167 : Forces 13 101 15 [1,3,14,10,0,7,5,11,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step415168 : Forces 13 101 15 [1,3,0,10,14,7,5,11,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step371153 : Forces 13 101 14 [1,3,0,10,0,7,5,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step415166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415167⟩, True.intro⟩, step415168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292556 : Forces 13 101 13 [1,3,0,10,0,7,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step371150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371151⟩, True.intro⟩, step371152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202033 : Forces 13 101 12 [1,3,0,10,0,7,5,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292556
  decide +kernel

theorem step371154 : Forces 13 101 14 [1,3,0,10,0,7,5,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371155 : Forces 13 101 14 [1,3,13,10,0,7,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371156 : Forces 13 101 14 [1,3,0,10,13,7,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step415169 : Forces 13 101 15 [1,3,0,10,0,7,5,13,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415170 : Forces 13 101 15 [1,3,14,10,0,7,5,13,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415171 : Forces 13 101 15 [1,3,0,10,14,7,5,13,9,11,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step371157 : Forces 13 101 14 [1,3,0,10,0,7,5,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step415169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415170⟩, True.intro⟩, step415171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292557 : Forces 13 101 13 [1,3,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step371154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371155⟩, True.intro⟩, step371156⟩, True.intro⟩, True.intro⟩, step371157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202034 : Forces 13 101 12 [1,3,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step292557
  decide +kernel

theorem step127765 : Forces 13 101 11 [1,3,0,10,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step202030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202031⟩, True.intro⟩, step202032⟩, True.intro⟩, True.intro⟩, step202033⟩, True.intro⟩, step202034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202035 : Forces 13 101 12 [1,3,0,0,10,7,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step202036 : Forces 13 101 12 [1,3,11,0,10,7,5,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step371158 : Forces 13 101 14 [1,3,0,11,10,7,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371159 : Forces 13 101 14 [1,3,13,11,10,7,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step371160 : Forces 13 101 14 [1,3,0,11,10,7,5,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step371161 : Forces 13 101 14 [1,3,0,11,10,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292558 : Forces 13 101 13 [1,3,0,11,10,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step371158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371160⟩, True.intro⟩, step371161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202037 : Forces 13 101 12 [1,3,0,11,10,7,5,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292558
  decide +kernel

theorem step371162 : Forces 13 101 14 [1,3,0,0,10,7,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371163 : Forces 13 101 14 [1,3,13,0,10,7,5,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371164 : Forces 13 101 14 [1,3,0,13,10,7,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step371165 : Forces 13 101 14 [1,3,0,0,10,7,5,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step292559 : Forces 13 101 13 [1,3,0,0,10,7,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step371162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371163⟩, step371164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202038 : Forces 13 101 12 [1,3,0,0,10,7,5,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292559
  decide +kernel

theorem step202039 : Forces 13 101 12 [1,3,0,0,10,7,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127766 : Forces 13 101 11 [1,3,0,0,10,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step202035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202036⟩, step202037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202038⟩, True.intro⟩, step202039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202040 : Forces 13 101 12 [1,3,0,0,0,7,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202041 : Forces 13 101 12 [1,3,11,0,0,7,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step371166 : Forces 13 101 14 [1,3,0,11,0,7,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371167 : Forces 13 101 14 [1,3,13,11,0,7,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step371168 : Forces 13 101 14 [1,3,0,11,13,7,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step371169 : Forces 13 101 14 [1,3,0,11,0,7,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292560 : Forces 13 101 13 [1,3,0,11,0,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step371166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371167⟩, True.intro⟩, step371168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202042 : Forces 13 101 12 [1,3,0,11,0,7,5,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292560
  decide +kernel

theorem step371170 : Forces 13 101 14 [1,3,0,0,11,7,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371171 : Forces 13 101 14 [1,3,13,0,11,7,5,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step371172 : Forces 13 101 14 [1,3,0,13,11,7,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step371173 : Forces 13 101 14 [1,3,0,0,11,7,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292561 : Forces 13 101 13 [1,3,0,0,11,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step371170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371171⟩, step371172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202043 : Forces 13 101 12 [1,3,0,0,11,7,5,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step292561
  decide +kernel

theorem step202044 : Forces 13 101 12 [1,3,0,0,0,7,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127767 : Forces 13 101 11 [1,3,0,0,0,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step202040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202041⟩, step202042⟩, step202043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202045 : Forces 13 101 12 [1,3,0,0,0,7,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step202046 : Forces 13 101 12 [1,3,11,0,0,7,5,0,9,10,6,2] [] Required := by
  refine priced 10000 [(385,p 0x2a4a0e25061e68841842082102),(769,p 0x264a0e21061e68841842082102),(384,p 0x264a0e21061e48841842082102),(1539,p 0x21081a2108)] ?_
  decide +kernel

theorem step371174 : Forces 13 101 14 [1,3,0,11,0,7,5,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371175 : Forces 13 101 14 [1,3,13,11,0,7,5,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371176 : Forces 13 101 14 [1,3,0,11,13,7,5,0,9,10,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step371177 : Forces 13 101 14 [1,3,0,11,0,7,5,13,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step292562 : Forces 13 101 13 [1,3,0,11,0,7,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step371174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371175⟩, True.intro⟩, step371176⟩, True.intro⟩, True.intro⟩, step371177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202047 : Forces 13 101 12 [1,3,0,11,0,7,5,0,9,10,6,2] [] Required := by
  refine advance 5 7 ?_ step292562
  decide +kernel

theorem step202048 : Forces 13 101 12 [1,3,0,0,11,7,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step202049 : Forces 13 101 12 [1,3,0,0,0,7,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step127768 : Forces 13 101 11 [1,3,0,0,0,7,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step202045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202046⟩, step202047⟩, step202048⟩, True.intro⟩, True.intro⟩, step202049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70258 : Forces 13 101 10 [1,3,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step127763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127764⟩, step127765⟩, step127766⟩, True.intro⟩, True.intro⟩, step127767⟩, True.intro⟩, step127768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127769 : Forces 13 101 11 [1,3,0,0,0,7,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step127770 : Forces 13 101 11 [1,3,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xaa6420e21061e58841842082102),(1,p 0x55321071a48841842082102),(1,p 0x1321081a2108),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step202050 : Forces 13 101 12 [1,3,0,10,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step202051 : Forces 13 101 12 [1,3,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step371178 : Forces 13 101 14 [1,3,0,10,11,7,5,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step371179 : Forces 13 101 14 [1,3,13,10,11,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371180 : Forces 13 101 14 [1,3,0,10,11,7,5,13,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step371181 : Forces 13 101 14 [1,3,0,10,11,7,5,0,13,9,6,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step292563 : Forces 13 101 13 [1,3,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step371178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371180⟩, step371181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202052 : Forces 13 101 12 [1,3,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step292563
  decide +kernel

theorem step371182 : Forces 13 101 14 [1,3,0,10,0,7,5,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371183 : Forces 13 101 14 [1,3,13,10,0,7,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371184 : Forces 13 101 14 [1,3,0,10,13,7,5,11,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step415172 : Forces 13 101 15 [1,3,0,10,0,7,5,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415173 : Forces 13 101 15 [1,3,14,10,0,7,5,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415174 : Forces 13 101 15 [1,3,0,10,14,7,5,11,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step371185 : Forces 13 101 14 [1,3,0,10,0,7,5,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step415172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415173⟩, True.intro⟩, step415174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292564 : Forces 13 101 13 [1,3,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step371182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371183⟩, True.intro⟩, step371184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202053 : Forces 13 101 12 [1,3,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step292564
  decide +kernel

theorem step371186 : Forces 13 101 14 [1,3,0,10,0,7,5,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371187 : Forces 13 101 14 [1,3,13,10,0,7,5,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371188 : Forces 13 101 14 [1,3,0,10,13,7,5,0,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step415175 : Forces 13 101 15 [1,3,0,10,0,7,5,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415176 : Forces 13 101 15 [1,3,14,10,0,7,5,13,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415177 : Forces 13 101 15 [1,3,0,10,14,7,5,13,11,9,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step371189 : Forces 13 101 14 [1,3,0,10,0,7,5,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step415175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415176⟩, True.intro⟩, step415177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292565 : Forces 13 101 13 [1,3,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step371186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371187⟩, True.intro⟩, step371188⟩, True.intro⟩, True.intro⟩, step371189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202054 : Forces 13 101 12 [1,3,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step292565
  decide +kernel

theorem step127771 : Forces 13 101 11 [1,3,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step202050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202051⟩, True.intro⟩, step202052⟩, True.intro⟩, True.intro⟩, step202053⟩, step202054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127772 : Forces 13 101 11 [1,3,0,0,10,7,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127773 : Forces 13 101 11 [1,3,0,0,0,7,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step202055 : Forces 13 101 12 [1,3,0,0,0,7,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step202056 : Forces 13 101 12 [1,3,11,0,0,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step371190 : Forces 13 101 14 [1,3,0,11,0,7,5,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step371191 : Forces 13 101 14 [1,3,13,11,0,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371192 : Forces 13 101 14 [1,3,0,11,13,7,5,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step371193 : Forces 13 101 14 [1,3,0,11,0,7,5,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step292566 : Forces 13 101 13 [1,3,0,11,0,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step371190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371191⟩, True.intro⟩, step371192⟩, True.intro⟩, True.intro⟩, step371193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202057 : Forces 13 101 12 [1,3,0,11,0,7,5,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step292566
  decide +kernel

theorem step371194 : Forces 13 101 14 [1,3,0,0,11,7,5,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step371195 : Forces 13 101 14 [1,3,13,0,11,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415178 : Forces 13 101 15 [1,3,0,13,11,7,5,0,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415179 : Forces 13 101 15 [1,3,14,13,11,7,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415180 : Forces 13 101 15 [1,3,0,13,11,7,5,14,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step371196 : Forces 13 101 14 [1,3,0,13,11,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step415178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371197 : Forces 13 101 14 [1,3,0,0,11,7,5,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step292567 : Forces 13 101 13 [1,3,0,0,11,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step371194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371195⟩, step371196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202058 : Forces 13 101 12 [1,3,0,0,11,7,5,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step292567
  decide +kernel

theorem step202059 : Forces 13 101 12 [1,3,0,0,0,7,5,11,10,9,6,2] [] Required := by
  refine priced 10002 [(476,p 0x44f24418820c2),(953,p 0x3cd24418820c2),(476,p 0x3cb1c318818c2)] ?_
  decide +kernel

theorem step127774 : Forces 13 101 11 [1,3,0,0,0,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step202055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202056⟩, step202057⟩, step202058⟩, True.intro⟩, True.intro⟩, step202059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70259 : Forces 13 101 10 [1,3,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step127769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127770⟩, step127771⟩, step127772⟩, True.intro⟩, True.intro⟩, step127773⟩, step127774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32772 : Forces 13 101 9 [1,3,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step70253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70254⟩, step70255⟩, step70256⟩, True.intro⟩, True.intro⟩, step70257⟩, step70258⟩, step70259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14567 : Forces 13 101 8 [1,3,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32772
  decide +kernel

end Pure13L101
