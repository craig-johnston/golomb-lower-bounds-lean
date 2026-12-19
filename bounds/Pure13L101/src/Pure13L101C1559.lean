import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42131 : Forces 13 101 9 [1,0,0,4,0,6,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step148846 : Forces 13 101 11 [1,8,0,4,0,6,7,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226896 : Forces 13 101 12 [1,8,10,4,0,6,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step226897 : Forces 13 101 12 [1,8,10,4,11,6,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step226898 : Forces 13 101 12 [1,8,10,4,0,6,7,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step320012 : Forces 13 101 13 [1,8,10,4,0,6,7,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320013 : Forces 13 101 13 [1,8,10,4,12,6,7,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step320014 : Forces 13 101 13 [1,8,10,4,0,6,7,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step320015 : Forces 13 101 13 [1,8,10,4,0,6,7,0,11,12,3,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step226899 : Forces 13 101 12 [1,8,10,4,0,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320013⟩, True.intro⟩, True.intro⟩, step320014⟩, True.intro⟩, step320015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226900 : Forces 13 101 12 [1,8,10,4,0,6,7,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148847 : Forces 13 101 11 [1,8,10,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226897⟩, True.intro⟩, True.intro⟩, step226898⟩, step226899⟩, step226900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226901 : Forces 13 101 12 [1,8,0,4,10,6,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226902 : Forces 13 101 12 [1,8,11,4,10,6,7,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step320016 : Forces 13 101 13 [1,8,0,4,10,6,7,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320017 : Forces 13 101 13 [1,8,12,4,10,6,7,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step320018 : Forces 13 101 13 [1,8,0,4,10,6,7,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step320019 : Forces 13 101 13 [1,8,0,4,10,6,7,11,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step226903 : Forces 13 101 12 [1,8,0,4,10,6,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step320016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320018⟩, step320019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320020 : Forces 13 101 13 [1,8,0,4,10,6,7,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320021 : Forces 13 101 13 [1,8,12,4,10,6,7,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step320022 : Forces 13 101 13 [1,8,0,4,10,6,7,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step320023 : Forces 13 101 13 [1,8,0,4,10,6,7,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step226904 : Forces 13 101 12 [1,8,0,4,10,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320022⟩, True.intro⟩, step320023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226905 : Forces 13 101 12 [1,8,0,4,10,6,7,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148848 : Forces 13 101 11 [1,8,0,4,10,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226903⟩, step226904⟩, step226905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226906 : Forces 13 101 12 [1,8,0,4,0,6,7,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226907 : Forces 13 101 12 [1,8,11,4,0,6,7,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step226908 : Forces 13 101 12 [1,8,0,4,11,6,7,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step320024 : Forces 13 101 13 [1,8,0,4,0,6,7,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320025 : Forces 13 101 13 [1,8,12,4,0,6,7,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425068 : Forces 13 101 15 [1,8,0,4,12,6,7,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425069 : Forces 13 101 15 [1,8,14,4,12,6,7,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step425070 : Forces 13 101 15 [1,8,0,4,12,6,7,10,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step388544 : Forces 13 101 14 [1,8,0,4,12,6,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step425068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320026 : Forces 13 101 13 [1,8,0,4,12,6,7,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step388544
  decide +kernel

theorem step320027 : Forces 13 101 13 [1,8,0,4,0,6,7,10,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226909 : Forces 13 101 12 [1,8,0,4,0,6,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step320024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320025⟩, True.intro⟩, step320026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320028 : Forces 13 101 13 [1,8,0,4,0,6,7,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320029 : Forces 13 101 13 [1,8,12,4,0,6,7,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320030 : Forces 13 101 13 [1,8,0,4,12,6,7,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320031 : Forces 13 101 13 [1,8,0,4,0,6,7,10,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step226910 : Forces 13 101 12 [1,8,0,4,0,6,7,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step320028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320029⟩, True.intro⟩, step320030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148849 : Forces 13 101 11 [1,8,0,4,0,6,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226907⟩, True.intro⟩, step226908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226909⟩, step226910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226911 : Forces 13 101 12 [1,8,0,4,0,6,7,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320032 : Forces 13 101 13 [1,8,11,4,0,6,7,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320033 : Forces 13 101 13 [1,8,11,4,12,6,7,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step320034 : Forces 13 101 13 [1,8,11,4,0,6,7,12,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step320035 : Forces 13 101 13 [1,8,11,4,0,6,7,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step226912 : Forces 13 101 12 [1,8,11,4,0,6,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320033⟩, True.intro⟩, True.intro⟩, step320034⟩, True.intro⟩, step320035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320036 : Forces 13 101 13 [1,8,0,4,11,6,7,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320037 : Forces 13 101 13 [1,8,12,4,11,6,7,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step425071 : Forces 13 101 15 [1,8,0,4,11,6,7,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425072 : Forces 13 101 15 [1,8,14,4,11,6,7,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425073 : Forces 13 101 15 [1,8,0,4,11,6,7,12,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388545 : Forces 13 101 14 [1,8,0,4,11,6,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320038 : Forces 13 101 13 [1,8,0,4,11,6,7,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step388545
  decide +kernel

theorem step320039 : Forces 13 101 13 [1,8,0,4,11,6,7,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226913 : Forces 13 101 12 [1,8,0,4,11,6,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320038⟩, True.intro⟩, step320039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320040 : Forces 13 101 13 [1,8,0,4,0,6,7,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320041 : Forces 13 101 13 [1,8,12,4,0,6,7,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step320042 : Forces 13 101 13 [1,8,0,4,12,6,7,11,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step425074 : Forces 13 101 15 [1,8,0,4,0,6,7,11,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step425075 : Forces 13 101 15 [1,8,14,4,0,6,7,11,10,12,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425076 : Forces 13 101 15 [1,8,0,4,14,6,7,11,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step388546 : Forces 13 101 14 [1,8,0,4,0,6,7,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step425074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425075⟩, True.intro⟩, step425076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320043 : Forces 13 101 13 [1,8,0,4,0,6,7,11,10,12,3,2] [] Required := by
  refine advance 5 7 ?_ step388546
  decide +kernel

theorem step226914 : Forces 13 101 12 [1,8,0,4,0,6,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step320040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320041⟩, True.intro⟩, step320042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320044 : Forces 13 101 13 [1,8,0,4,0,6,7,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320045 : Forces 13 101 13 [1,8,12,4,0,6,7,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320046 : Forces 13 101 13 [1,8,0,4,12,6,7,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step441789 : Forces 13 101 16 [1,8,0,4,0,6,7,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441790 : Forces 13 101 16 [1,8,15,4,0,6,7,12,10,11,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step441791 : Forces 13 101 16 [1,8,0,4,15,6,7,12,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step425077 : Forces 13 101 15 [1,8,0,4,0,6,7,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step441789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441790⟩, True.intro⟩, step441791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388547 : Forces 13 101 14 [1,8,0,4,0,6,7,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425077
  decide +kernel

theorem step320047 : Forces 13 101 13 [1,8,0,4,0,6,7,12,10,11,3,2] [] Required := by
  refine advance 5 7 ?_ step388547
  decide +kernel

theorem step226915 : Forces 13 101 12 [1,8,0,4,0,6,7,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step320044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320045⟩, True.intro⟩, step320046⟩, True.intro⟩, True.intro⟩, step320047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148850 : Forces 13 101 11 [1,8,0,4,0,6,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226912⟩, True.intro⟩, step226913⟩, True.intro⟩, True.intro⟩, step226914⟩, True.intro⟩, step226915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148851 : Forces 13 101 11 [1,8,0,4,0,6,7,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87090 : Forces 13 101 10 [1,8,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148847⟩, True.intro⟩, step148848⟩, True.intro⟩, True.intro⟩, step148849⟩, step148850⟩, step148851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42132 : Forces 13 101 9 [1,8,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87090
  decide +kernel

theorem step87091 : Forces 13 101 10 [1,0,8,4,0,6,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87092 : Forces 13 101 10 [1,9,8,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c62902946),(1,p 0x32aa6420e21061a3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step87093 : Forces 13 101 10 [1,0,8,4,9,6,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step148852 : Forces 13 101 11 [1,0,8,4,0,6,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148853 : Forces 13 101 11 [1,10,8,4,0,6,7,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step148854 : Forces 13 101 11 [1,0,8,4,10,6,7,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148855 : Forces 13 101 11 [1,0,8,4,0,6,7,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148856 : Forces 13 101 11 [1,0,8,4,0,6,7,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87094 : Forces 13 101 10 [1,0,8,4,0,6,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148853⟩, True.intro⟩, True.intro⟩, step148854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148855⟩, step148856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87095 : Forces 13 101 10 [1,0,8,4,0,6,7,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87096 : Forces 13 101 10 [1,0,8,4,0,6,7,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42133 : Forces 13 101 9 [1,0,8,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87092⟩, True.intro⟩, True.intro⟩, step87093⟩, True.intro⟩, True.intro⟩, step87094⟩, step87095⟩, step87096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42134 : Forces 13 101 9 [1,0,0,4,8,6,7,0,0,0,3,2] [] Required := by
  refine priced 10006 [(323,p 0x32cb2620e290612828941079e3882),(645,p 0x1965325071083084146922082),(645,p 0x65321080a1082)] ?_
  decide +kernel

theorem step87097 : Forces 13 101 10 [1,0,0,4,0,6,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step226916 : Forces 13 101 12 [1,9,0,4,0,6,7,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226917 : Forces 13 101 12 [1,9,11,4,0,6,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226918 : Forces 13 101 12 [1,9,0,4,11,6,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320048 : Forces 13 101 13 [1,9,0,4,0,6,7,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320049 : Forces 13 101 13 [1,9,12,4,0,6,7,8,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320050 : Forces 13 101 13 [1,9,0,4,12,6,7,8,11,0,3,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520528e34618830c2),(535,p 0xc98a48c520528e34518828c2),(179,p 0x64c524629034518828c2),(178,p 0x64c524529024318818c2)] ?_
  decide +kernel

theorem step320051 : Forces 13 101 13 [1,9,0,4,0,6,7,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step226919 : Forces 13 101 12 [1,9,0,4,0,6,7,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step320048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320049⟩, True.intro⟩, step320050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320052 : Forces 13 101 13 [1,9,0,4,0,6,7,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320053 : Forces 13 101 13 [1,9,12,4,0,6,7,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320054 : Forces 13 101 13 [1,9,0,4,12,6,7,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320055 : Forces 13 101 13 [1,9,0,4,0,6,7,8,12,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step226920 : Forces 13 101 12 [1,9,0,4,0,6,7,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step320052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320053⟩, True.intro⟩, step320054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148857 : Forces 13 101 11 [1,9,0,4,0,6,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226917⟩, True.intro⟩, step226918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226919⟩, step226920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87098 : Forces 13 101 10 [1,9,0,4,0,6,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148857
  decide +kernel

theorem step87099 : Forces 13 101 10 [1,0,9,4,0,6,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step87100 : Forces 13 101 10 [1,0,0,4,9,6,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step148858 : Forces 13 101 11 [1,0,0,4,0,6,7,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320056 : Forces 13 101 13 [1,10,0,4,0,6,7,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step425078 : Forces 13 101 15 [1,10,12,4,0,6,7,8,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step425079 : Forces 13 101 15 [1,10,12,4,14,6,7,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step425080 : Forces 13 101 15 [1,10,12,4,0,6,7,8,9,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step388548 : Forces 13 101 14 [1,10,12,4,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step425078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320057 : Forces 13 101 13 [1,10,12,4,0,6,7,8,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step388548
  decide +kernel

theorem step320058 : Forces 13 101 13 [1,10,0,4,12,6,7,8,9,0,3,2] [] Required := by
  refine priced 4998 [(345,p 0xc98a48c520528e34518828c2),(172,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320059 : Forces 13 101 13 [1,10,0,4,0,6,7,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226921 : Forces 13 101 12 [1,10,0,4,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step320056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320057⟩, True.intro⟩, step320058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148859 : Forces 13 101 11 [1,10,0,4,0,6,7,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226921
  decide +kernel

theorem step226922 : Forces 13 101 12 [1,0,10,4,0,6,7,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226923 : Forces 13 101 12 [1,11,10,4,0,6,7,8,9,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step226924 : Forces 13 101 12 [1,0,10,4,11,6,7,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226925 : Forces 13 101 12 [1,0,10,4,0,6,7,8,9,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148860 : Forces 13 101 11 [1,0,10,4,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step226922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226923⟩, True.intro⟩, True.intro⟩, step226924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148861 : Forces 13 101 11 [1,0,0,4,10,6,7,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c5205962882),(1,p 0x64c5244922082),(1,p 0xc52838e1882)] ?_
  decide +kernel

theorem step148862 : Forces 13 101 11 [1,0,0,4,0,6,7,8,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87101 : Forces 13 101 10 [1,0,0,4,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148859⟩, step148860⟩, True.intro⟩, step148861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148863 : Forces 13 101 11 [1,0,0,4,0,6,7,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step148864 : Forces 13 101 11 [1,10,0,4,0,6,7,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step148865 : Forces 13 101 11 [1,0,10,4,0,6,7,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148866 : Forces 13 101 11 [1,0,0,4,10,6,7,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step148867 : Forces 13 101 11 [1,0,0,4,0,6,7,8,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step87102 : Forces 13 101 10 [1,0,0,4,0,6,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step148863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148864⟩, step148865⟩, True.intro⟩, step148866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42135 : Forces 13 101 9 [1,0,0,4,0,6,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87098⟩, step87099⟩, True.intro⟩, step87100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87101⟩, step87102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87103 : Forces 13 101 10 [1,0,0,4,0,6,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step226926 : Forces 13 101 12 [1,9,0,4,0,6,7,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320060 : Forces 13 101 13 [1,9,11,4,0,6,7,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320061 : Forces 13 101 13 [1,9,11,4,12,6,7,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step320062 : Forces 13 101 13 [1,9,11,4,0,6,7,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step320063 : Forces 13 101 13 [1,9,11,4,0,6,7,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step226927 : Forces 13 101 12 [1,9,11,4,0,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320061⟩, True.intro⟩, True.intro⟩, step320062⟩, True.intro⟩, step320063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320064 : Forces 13 101 13 [1,9,0,4,11,6,7,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320065 : Forces 13 101 13 [1,9,12,4,11,6,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step320066 : Forces 13 101 13 [1,9,0,4,11,6,7,12,8,0,3,2] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c628c3c618830c2),(256,p 0x64c52462903c618830c2)] ?_
  decide +kernel

theorem step320067 : Forces 13 101 13 [1,9,0,4,11,6,7,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226928 : Forces 13 101 12 [1,9,0,4,11,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320066⟩, True.intro⟩, step320067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320068 : Forces 13 101 13 [1,9,0,4,0,6,7,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320069 : Forces 13 101 13 [1,9,12,4,0,6,7,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step320070 : Forces 13 101 13 [1,9,0,4,12,6,7,11,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step320071 : Forces 13 101 13 [1,9,0,4,0,6,7,11,8,12,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step226929 : Forces 13 101 12 [1,9,0,4,0,6,7,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step320068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320069⟩, True.intro⟩, step320070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320072 : Forces 13 101 13 [1,9,0,4,0,6,7,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320073 : Forces 13 101 13 [1,9,12,4,0,6,7,0,8,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320074 : Forces 13 101 13 [1,9,0,4,12,6,7,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320075 : Forces 13 101 13 [1,9,0,4,0,6,7,12,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step226930 : Forces 13 101 12 [1,9,0,4,0,6,7,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step320072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320073⟩, True.intro⟩, step320074⟩, True.intro⟩, True.intro⟩, step320075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148868 : Forces 13 101 11 [1,9,0,4,0,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226927⟩, True.intro⟩, step226928⟩, True.intro⟩, True.intro⟩, step226929⟩, True.intro⟩, step226930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87104 : Forces 13 101 10 [1,9,0,4,0,6,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148868
  decide +kernel

theorem step87105 : Forces 13 101 10 [1,0,9,4,0,6,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step87106 : Forces 13 101 10 [1,0,0,4,9,6,7,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step148869 : Forces 13 101 11 [1,0,0,4,0,6,7,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320076 : Forces 13 101 13 [1,10,0,4,0,6,7,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320077 : Forces 13 101 13 [1,10,12,4,0,6,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320078 : Forces 13 101 13 [1,10,0,4,12,6,7,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320079 : Forces 13 101 13 [1,10,0,4,0,6,7,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226931 : Forces 13 101 12 [1,10,0,4,0,6,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step320076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320077⟩, True.intro⟩, step320078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148870 : Forces 13 101 11 [1,10,0,4,0,6,7,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226931
  decide +kernel

theorem step148871 : Forces 13 101 11 [1,0,10,4,0,6,7,9,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e394814a3122082)] ?_
  decide +kernel

theorem step148872 : Forces 13 101 11 [1,0,0,4,10,6,7,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148873 : Forces 13 101 11 [1,0,0,4,0,6,7,9,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87107 : Forces 13 101 10 [1,0,0,4,0,6,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step148869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148870⟩, step148871⟩, True.intro⟩, step148872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87108 : Forces 13 101 10 [1,0,0,4,0,6,7,0,8,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3c72904922082)] ?_
  decide +kernel

theorem step42136 : Forces 13 101 9 [1,0,0,4,0,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87104⟩, step87105⟩, True.intro⟩, step87106⟩, True.intro⟩, True.intro⟩, step87107⟩, True.intro⟩, step87108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42137 : Forces 13 101 9 [1,0,0,4,0,6,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19094 : Forces 13 101 8 [1,0,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42132⟩, step42133⟩, True.intro⟩, step42134⟩, True.intro⟩, True.intro⟩, step42135⟩, step42136⟩, step42137⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
