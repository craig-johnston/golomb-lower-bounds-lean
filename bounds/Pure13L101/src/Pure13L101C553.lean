import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62824 : Forces 13 101 10 [1,3,0,0,0,6,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step62825 : Forces 13 101 10 [1,3,9,0,0,6,8,0,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e68841842082102),(1428,p 0x174d121071a2108)] ?_
  decide +kernel

theorem step116196 : Forces 13 101 11 [1,3,0,9,0,6,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116197 : Forces 13 101 11 [1,3,10,9,0,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185018 : Forces 13 101 12 [1,3,0,9,10,6,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185019 : Forces 13 101 12 [1,3,11,9,10,6,8,0,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step185020 : Forces 13 101 12 [1,3,0,9,10,6,8,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step273060 : Forces 13 101 13 [1,3,0,9,10,6,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273061 : Forces 13 101 13 [1,3,12,9,10,6,8,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step360159 : Forces 13 101 14 [1,3,0,9,10,6,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360160 : Forces 13 101 14 [1,3,13,9,10,6,8,12,11,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step360161 : Forces 13 101 14 [1,3,0,9,10,6,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273062 : Forces 13 101 13 [1,3,0,9,10,6,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step360159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273063 : Forces 13 101 13 [1,3,0,9,10,6,8,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185021 : Forces 13 101 12 [1,3,0,9,10,6,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273062⟩, True.intro⟩, step273063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273064 : Forces 13 101 13 [1,3,0,9,10,6,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step273065 : Forces 13 101 13 [1,3,12,9,10,6,8,0,0,11,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step434602 : Forces 13 101 16 [1,3,0,9,10,6,8,12,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434603 : Forces 13 101 16 [1,3,15,9,10,6,8,12,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434604 : Forces 13 101 16 [1,3,0,9,10,6,8,12,15,11,2,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step409558 : Forces 13 101 15 [1,3,0,9,10,6,8,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step434602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360162 : Forces 13 101 14 [1,3,0,9,10,6,8,12,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step409558
  decide +kernel

theorem step273066 : Forces 13 101 13 [1,3,0,9,10,6,8,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360162
  decide +kernel

theorem step273067 : Forces 13 101 13 [1,3,0,9,10,6,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step185022 : Forces 13 101 12 [1,3,0,9,10,6,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step273064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273066⟩, step273067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116198 : Forces 13 101 11 [1,3,0,9,10,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185020⟩, step185021⟩, step185022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185023 : Forces 13 101 12 [1,3,0,9,0,6,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185024 : Forces 13 101 12 [1,3,11,9,0,6,8,10,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step273068 : Forces 13 101 13 [1,3,0,9,11,6,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273069 : Forces 13 101 13 [1,3,12,9,11,6,8,10,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step360163 : Forces 13 101 14 [1,3,0,9,11,6,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360164 : Forces 13 101 14 [1,3,13,9,11,6,8,10,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step360165 : Forces 13 101 14 [1,3,0,9,11,6,8,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273070 : Forces 13 101 13 [1,3,0,9,11,6,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step360163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273071 : Forces 13 101 13 [1,3,0,9,11,6,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185025 : Forces 13 101 12 [1,3,0,9,11,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273070⟩, step273071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273072 : Forces 13 101 13 [1,3,0,9,0,6,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273073 : Forces 13 101 13 [1,3,12,9,0,6,8,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step273074 : Forces 13 101 13 [1,3,0,9,12,6,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273075 : Forces 13 101 13 [1,3,0,9,0,6,8,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185026 : Forces 13 101 12 [1,3,0,9,0,6,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273073⟩, True.intro⟩, step273074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185027 : Forces 13 101 12 [1,3,0,9,0,6,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116199 : Forces 13 101 11 [1,3,0,9,0,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185024⟩, True.intro⟩, step185025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185026⟩, step185027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185028 : Forces 13 101 12 [1,3,0,9,0,6,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185029 : Forces 13 101 12 [1,3,11,9,0,6,8,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273076 : Forces 13 101 13 [1,3,0,9,11,6,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273077 : Forces 13 101 13 [1,3,12,9,11,6,8,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step273078 : Forces 13 101 13 [1,3,0,9,11,6,8,12,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step273079 : Forces 13 101 13 [1,3,0,9,11,6,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185030 : Forces 13 101 12 [1,3,0,9,11,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273078⟩, True.intro⟩, step273079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273080 : Forces 13 101 13 [1,3,0,9,0,6,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273081 : Forces 13 101 13 [1,3,12,9,0,6,8,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step273082 : Forces 13 101 13 [1,3,0,9,12,6,8,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273083 : Forces 13 101 13 [1,3,0,9,0,6,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185031 : Forces 13 101 12 [1,3,0,9,0,6,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step273080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273081⟩, True.intro⟩, step273082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273084 : Forces 13 101 13 [1,3,0,9,0,6,8,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273085 : Forces 13 101 13 [1,3,12,9,0,6,8,0,10,11,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step273086 : Forces 13 101 13 [1,3,0,9,12,6,8,0,10,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273087 : Forces 13 101 13 [1,3,0,9,0,6,8,12,10,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step185032 : Forces 13 101 12 [1,3,0,9,0,6,8,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step273084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273085⟩, True.intro⟩, step273086⟩, True.intro⟩, True.intro⟩, step273087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116200 : Forces 13 101 11 [1,3,0,9,0,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185029⟩, True.intro⟩, step185030⟩, True.intro⟩, True.intro⟩, step185031⟩, True.intro⟩, step185032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185033 : Forces 13 101 12 [1,3,0,9,0,6,8,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step185034 : Forces 13 101 12 [1,3,11,9,0,6,8,0,0,10,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step185035 : Forces 13 101 12 [1,3,0,9,11,6,8,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step360166 : Forces 13 101 14 [1,3,0,9,0,6,8,11,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360167 : Forces 13 101 14 [1,3,13,9,0,6,8,11,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360168 : Forces 13 101 14 [1,3,0,9,13,6,8,11,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step360169 : Forces 13 101 14 [1,3,0,9,0,6,8,11,13,10,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step273088 : Forces 13 101 13 [1,3,0,9,0,6,8,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step360166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360167⟩, True.intro⟩, step360168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185036 : Forces 13 101 12 [1,3,0,9,0,6,8,11,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273088
  decide +kernel

theorem step185037 : Forces 13 101 12 [1,3,0,9,0,6,8,0,11,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step116201 : Forces 13 101 11 [1,3,0,9,0,6,8,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step185033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185034⟩, True.intro⟩, step185035⟩, True.intro⟩, True.intro⟩, step185036⟩, step185037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62826 : Forces 13 101 10 [1,3,0,9,0,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116197⟩, True.intro⟩, step116198⟩, True.intro⟩, True.intro⟩, step116199⟩, step116200⟩, step116201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116202 : Forces 13 101 11 [1,3,0,0,9,6,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116203 : Forces 13 101 11 [1,3,10,0,9,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185038 : Forces 13 101 12 [1,3,0,10,9,6,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185039 : Forces 13 101 12 [1,3,11,10,9,6,8,0,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step185040 : Forces 13 101 12 [1,3,0,10,9,6,8,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step273089 : Forces 13 101 13 [1,3,0,10,9,6,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273090 : Forces 13 101 13 [1,3,12,10,9,6,8,0,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273091 : Forces 13 101 13 [1,3,0,10,9,6,8,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step273092 : Forces 13 101 13 [1,3,0,10,9,6,8,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185041 : Forces 13 101 12 [1,3,0,10,9,6,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273091⟩, True.intro⟩, step273092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273093 : Forces 13 101 13 [1,3,0,10,9,6,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step273094 : Forces 13 101 13 [1,3,12,10,9,6,8,0,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273095 : Forces 13 101 13 [1,3,0,10,9,6,8,12,0,11,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x4a521c318818c2),(6667,p 0x4a52)] ?_
  decide +kernel

theorem step273096 : Forces 13 101 13 [1,3,0,10,9,6,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step185042 : Forces 13 101 12 [1,3,0,10,9,6,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step273093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273095⟩, step273096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116204 : Forces 13 101 11 [1,3,0,10,9,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185040⟩, step185041⟩, step185042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185043 : Forces 13 101 12 [1,3,0,0,9,6,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185044 : Forces 13 101 12 [1,3,11,0,9,6,8,10,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273097 : Forces 13 101 13 [1,3,0,11,9,6,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273098 : Forces 13 101 13 [1,3,12,11,9,6,8,10,0,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step360170 : Forces 13 101 14 [1,3,0,11,9,6,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360171 : Forces 13 101 14 [1,3,13,11,9,6,8,10,12,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360172 : Forces 13 101 14 [1,3,0,11,9,6,8,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273099 : Forces 13 101 13 [1,3,0,11,9,6,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step360170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273100 : Forces 13 101 13 [1,3,0,11,9,6,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185045 : Forces 13 101 12 [1,3,0,11,9,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273099⟩, step273100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273101 : Forces 13 101 13 [1,3,0,0,9,6,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273102 : Forces 13 101 13 [1,3,12,0,9,6,8,10,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273103 : Forces 13 101 13 [1,3,0,12,9,6,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273104 : Forces 13 101 13 [1,3,0,0,9,6,8,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185046 : Forces 13 101 12 [1,3,0,0,9,6,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273102⟩, step273103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185047 : Forces 13 101 12 [1,3,0,0,9,6,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116205 : Forces 13 101 11 [1,3,0,0,9,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185044⟩, step185045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185046⟩, step185047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185048 : Forces 13 101 12 [1,3,0,0,9,6,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185049 : Forces 13 101 12 [1,3,11,0,9,6,8,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273105 : Forces 13 101 13 [1,3,0,11,9,6,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273106 : Forces 13 101 13 [1,3,12,11,9,6,8,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step273107 : Forces 13 101 13 [1,3,0,11,9,6,8,12,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step273108 : Forces 13 101 13 [1,3,0,11,9,6,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185050 : Forces 13 101 12 [1,3,0,11,9,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273107⟩, True.intro⟩, step273108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273109 : Forces 13 101 13 [1,3,0,0,9,6,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273110 : Forces 13 101 13 [1,3,12,0,9,6,8,11,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273111 : Forces 13 101 13 [1,3,0,12,9,6,8,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273112 : Forces 13 101 13 [1,3,0,0,9,6,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185051 : Forces 13 101 12 [1,3,0,0,9,6,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step273109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273110⟩, step273111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185052 : Forces 13 101 12 [1,3,0,0,9,6,8,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116206 : Forces 13 101 11 [1,3,0,0,9,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185049⟩, step185050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185051⟩, True.intro⟩, step185052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116207 : Forces 13 101 11 [1,3,0,0,9,6,8,0,0,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step62827 : Forces 13 101 10 [1,3,0,0,9,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116203⟩, step116204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116205⟩, step116206⟩, step116207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116208 : Forces 13 101 11 [1,3,0,0,0,6,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116209 : Forces 13 101 11 [1,3,10,0,0,6,8,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185053 : Forces 13 101 12 [1,3,0,10,0,6,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185054 : Forces 13 101 12 [1,3,11,10,0,6,8,9,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step185055 : Forces 13 101 12 [1,3,0,10,11,6,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step273113 : Forces 13 101 13 [1,3,0,10,0,6,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step360173 : Forces 13 101 14 [1,3,12,10,0,6,8,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360174 : Forces 13 101 14 [1,3,12,10,13,6,8,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step360175 : Forces 13 101 14 [1,3,12,10,0,6,8,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273114 : Forces 13 101 13 [1,3,12,10,0,6,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step360173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273115 : Forces 13 101 13 [1,3,0,10,12,6,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273116 : Forces 13 101 13 [1,3,0,10,0,6,8,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185056 : Forces 13 101 12 [1,3,0,10,0,6,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273114⟩, True.intro⟩, step273115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273117 : Forces 13 101 13 [1,3,0,10,0,6,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273118 : Forces 13 101 13 [1,3,12,10,0,6,8,9,0,11,2,5] [] Required := by
  refine priced 8 [(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step273119 : Forces 13 101 13 [1,3,0,10,12,6,8,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273120 : Forces 13 101 13 [1,3,0,10,0,6,8,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step185057 : Forces 13 101 12 [1,3,0,10,0,6,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step273117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273118⟩, True.intro⟩, step273119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116210 : Forces 13 101 11 [1,3,0,10,0,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185054⟩, True.intro⟩, step185055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185056⟩, step185057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185058 : Forces 13 101 12 [1,3,0,0,10,6,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185059 : Forces 13 101 12 [1,3,11,0,10,6,8,9,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273121 : Forces 13 101 13 [1,3,0,11,10,6,8,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273122 : Forces 13 101 13 [1,3,12,11,10,6,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step273123 : Forces 13 101 13 [1,3,0,11,10,6,8,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273124 : Forces 13 101 13 [1,3,0,11,10,6,8,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185060 : Forces 13 101 12 [1,3,0,11,10,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273123⟩, step273124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273125 : Forces 13 101 13 [1,3,0,0,10,6,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273126 : Forces 13 101 13 [1,3,12,0,10,6,8,9,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step273127 : Forces 13 101 13 [1,3,0,12,10,6,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273128 : Forces 13 101 13 [1,3,0,0,10,6,8,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185061 : Forces 13 101 12 [1,3,0,0,10,6,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273126⟩, step273127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185062 : Forces 13 101 12 [1,3,0,0,10,6,8,9,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step116211 : Forces 13 101 11 [1,3,0,0,10,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185059⟩, step185060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185061⟩, step185062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185063 : Forces 13 101 12 [1,3,0,0,0,6,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185064 : Forces 13 101 12 [1,3,11,0,0,6,8,9,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273129 : Forces 13 101 13 [1,3,0,11,0,6,8,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273130 : Forces 13 101 13 [1,3,12,11,0,6,8,9,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273131 : Forces 13 101 13 [1,3,0,11,12,6,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step273132 : Forces 13 101 13 [1,3,0,11,0,6,8,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185065 : Forces 13 101 12 [1,3,0,11,0,6,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step273129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273130⟩, True.intro⟩, step273131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185066 : Forces 13 101 12 [1,3,0,0,11,6,8,9,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185067 : Forces 13 101 12 [1,3,0,0,0,6,8,9,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step116212 : Forces 13 101 11 [1,3,0,0,0,6,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step185063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185064⟩, step185065⟩, step185066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116213 : Forces 13 101 11 [1,3,0,0,0,6,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62828 : Forces 13 101 10 [1,3,0,0,0,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116209⟩, step116210⟩, step116211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116212⟩, step116213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116214 : Forces 13 101 11 [1,3,0,0,0,6,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step116215 : Forces 13 101 11 [1,3,10,0,0,6,8,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185068 : Forces 13 101 12 [1,3,0,10,0,6,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185069 : Forces 13 101 12 [1,3,11,10,0,6,8,0,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273133 : Forces 13 101 13 [1,3,0,10,11,6,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273134 : Forces 13 101 13 [1,3,12,10,11,6,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step273135 : Forces 13 101 13 [1,3,0,10,11,6,8,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273136 : Forces 13 101 13 [1,3,0,10,11,6,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185070 : Forces 13 101 12 [1,3,0,10,11,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273135⟩, True.intro⟩, step273136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273137 : Forces 13 101 13 [1,3,0,10,0,6,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273138 : Forces 13 101 13 [1,3,12,10,0,6,8,11,9,0,2,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step273139 : Forces 13 101 13 [1,3,0,10,12,6,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273140 : Forces 13 101 13 [1,3,0,10,0,6,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185071 : Forces 13 101 12 [1,3,0,10,0,6,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273138⟩, True.intro⟩, step273139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273141 : Forces 13 101 13 [1,3,0,10,0,6,8,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273142 : Forces 13 101 13 [1,3,12,10,0,6,8,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step273143 : Forces 13 101 13 [1,3,0,10,12,6,8,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273144 : Forces 13 101 13 [1,3,0,10,0,6,8,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step185072 : Forces 13 101 12 [1,3,0,10,0,6,8,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step273141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273142⟩, True.intro⟩, step273143⟩, True.intro⟩, True.intro⟩, step273144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116216 : Forces 13 101 11 [1,3,0,10,0,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185069⟩, True.intro⟩, step185070⟩, True.intro⟩, True.intro⟩, step185071⟩, True.intro⟩, step185072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185073 : Forces 13 101 12 [1,3,0,0,10,6,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185074 : Forces 13 101 12 [1,3,11,0,10,6,8,0,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273145 : Forces 13 101 13 [1,3,0,11,10,6,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273146 : Forces 13 101 13 [1,3,12,11,10,6,8,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step273147 : Forces 13 101 13 [1,3,0,11,10,6,8,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273148 : Forces 13 101 13 [1,3,0,11,10,6,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185075 : Forces 13 101 12 [1,3,0,11,10,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273147⟩, True.intro⟩, step273148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273149 : Forces 13 101 13 [1,3,0,0,10,6,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273150 : Forces 13 101 13 [1,3,12,0,10,6,8,11,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step273151 : Forces 13 101 13 [1,3,0,12,10,6,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273152 : Forces 13 101 13 [1,3,0,0,10,6,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185076 : Forces 13 101 12 [1,3,0,0,10,6,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273150⟩, step273151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185077 : Forces 13 101 12 [1,3,0,0,10,6,8,0,9,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step116217 : Forces 13 101 11 [1,3,0,0,10,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185074⟩, step185075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185076⟩, True.intro⟩, step185077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185078 : Forces 13 101 12 [1,3,0,0,0,6,8,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185079 : Forces 13 101 12 [1,3,11,0,0,6,8,10,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273153 : Forces 13 101 13 [1,3,0,11,0,6,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273154 : Forces 13 101 13 [1,3,12,11,0,6,8,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273155 : Forces 13 101 13 [1,3,0,11,12,6,8,10,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273156 : Forces 13 101 13 [1,3,0,11,0,6,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185080 : Forces 13 101 12 [1,3,0,11,0,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273154⟩, True.intro⟩, step273155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273157 : Forces 13 101 13 [1,3,0,0,11,6,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360176 : Forces 13 101 14 [1,3,12,0,11,6,8,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360177 : Forces 13 101 14 [1,3,12,13,11,6,8,10,9,0,2,5] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step360178 : Forces 13 101 14 [1,3,12,0,11,6,8,10,9,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step273158 : Forces 13 101 13 [1,3,12,0,11,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360179 : Forces 13 101 14 [1,3,0,12,11,6,8,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360180 : Forces 13 101 14 [1,3,13,12,11,6,8,10,9,0,2,5] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step360181 : Forces 13 101 14 [1,3,0,12,11,6,8,10,9,13,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step273159 : Forces 13 101 13 [1,3,0,12,11,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273160 : Forces 13 101 13 [1,3,0,0,11,6,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185081 : Forces 13 101 12 [1,3,0,0,11,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273158⟩, step273159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185082 : Forces 13 101 12 [1,3,0,0,0,6,8,10,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116218 : Forces 13 101 11 [1,3,0,0,0,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step185078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185079⟩, step185080⟩, step185081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116219 : Forces 13 101 11 [1,3,0,0,0,6,8,0,9,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step62829 : Forces 13 101 10 [1,3,0,0,0,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116215⟩, step116216⟩, step116217⟩, True.intro⟩, True.intro⟩, step116218⟩, True.intro⟩, step116219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62830 : Forces 13 101 10 [1,3,0,0,0,6,8,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step29512 : Forces 13 101 9 [1,3,0,0,0,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62825⟩, step62826⟩, step62827⟩, True.intro⟩, True.intro⟩, step62828⟩, step62829⟩, step62830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62831 : Forces 13 101 10 [1,3,0,0,0,6,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116220 : Forces 13 101 11 [1,3,9,0,0,6,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step116221 : Forces 13 101 11 [1,3,9,10,0,6,0,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step116222 : Forces 13 101 11 [1,3,9,0,10,6,0,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb92948739c2108),(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step116223 : Forces 13 101 11 [1,3,9,0,0,6,10,8,0,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x32992940d2c420c2104),(1,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step185083 : Forces 13 101 12 [1,3,9,0,0,6,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step185084 : Forces 13 101 12 [1,3,9,11,0,6,0,8,10,0,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a4911ce61a2948),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step185085 : Forces 13 101 12 [1,3,9,0,11,6,0,8,10,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step185086 : Forces 13 101 12 [1,3,9,0,0,6,11,8,10,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2d4a1a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step185087 : Forces 13 101 12 [1,3,9,0,0,6,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116224 : Forces 13 101 11 [1,3,9,0,0,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185084⟩, step185085⟩, True.intro⟩, step185086⟩, True.intro⟩, True.intro⟩, step185087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116225 : Forces 13 101 11 [1,3,9,0,0,6,0,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62832 : Forces 13 101 10 [1,3,9,0,0,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116221⟩, step116222⟩, True.intro⟩, step116223⟩, True.intro⟩, step116224⟩, step116225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116226 : Forces 13 101 11 [1,3,0,9,0,6,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116227 : Forces 13 101 11 [1,3,10,9,0,6,0,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step185088 : Forces 13 101 12 [1,3,0,9,10,6,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185089 : Forces 13 101 12 [1,3,11,9,10,6,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185090 : Forces 13 101 12 [1,3,0,9,10,6,11,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step185091 : Forces 13 101 12 [1,3,0,9,10,6,0,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273161 : Forces 13 101 13 [1,3,0,9,10,6,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step273162 : Forces 13 101 13 [1,3,12,9,10,6,0,8,0,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step273163 : Forces 13 101 13 [1,3,0,9,10,6,12,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273164 : Forces 13 101 13 [1,3,0,9,10,6,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step185092 : Forces 13 101 12 [1,3,0,9,10,6,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273163⟩, True.intro⟩, step273164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116228 : Forces 13 101 11 [1,3,0,9,10,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185090⟩, True.intro⟩, step185091⟩, step185092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185093 : Forces 13 101 12 [1,3,0,9,0,6,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185094 : Forces 13 101 12 [1,3,11,9,0,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step273165 : Forces 13 101 13 [1,3,0,9,11,6,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273166 : Forces 13 101 13 [1,3,12,9,11,6,10,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step273167 : Forces 13 101 13 [1,3,0,9,11,6,10,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step360182 : Forces 13 101 14 [1,3,0,9,11,6,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360183 : Forces 13 101 14 [1,3,13,9,11,6,10,8,0,12,2,5] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step360184 : Forces 13 101 14 [1,3,0,9,11,6,10,8,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step273168 : Forces 13 101 13 [1,3,0,9,11,6,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step360182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185095 : Forces 13 101 12 [1,3,0,9,11,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273167⟩, step273168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273169 : Forces 13 101 13 [1,3,0,9,0,6,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273170 : Forces 13 101 13 [1,3,12,9,0,6,10,8,11,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step273171 : Forces 13 101 13 [1,3,0,9,12,6,10,8,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273172 : Forces 13 101 13 [1,3,0,9,0,6,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185096 : Forces 13 101 12 [1,3,0,9,0,6,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273170⟩, True.intro⟩, step273171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185097 : Forces 13 101 12 [1,3,0,9,0,6,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116229 : Forces 13 101 11 [1,3,0,9,0,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185094⟩, True.intro⟩, step185095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185096⟩, step185097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185098 : Forces 13 101 12 [1,3,0,9,0,6,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273173 : Forces 13 101 13 [1,3,11,9,0,6,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step273174 : Forces 13 101 13 [1,3,11,9,12,6,0,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273175 : Forces 13 101 13 [1,3,11,9,0,6,12,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273176 : Forces 13 101 13 [1,3,11,9,0,6,0,8,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185099 : Forces 13 101 12 [1,3,11,9,0,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273174⟩, True.intro⟩, step273175⟩, True.intro⟩, True.intro⟩, step273176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273177 : Forces 13 101 13 [1,3,0,9,11,6,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273178 : Forces 13 101 13 [1,3,12,9,11,6,0,8,10,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step273179 : Forces 13 101 13 [1,3,0,9,11,6,12,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step360185 : Forces 13 101 14 [1,3,0,9,11,6,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360186 : Forces 13 101 14 [1,3,13,9,11,6,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step360187 : Forces 13 101 14 [1,3,0,9,11,6,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step273180 : Forces 13 101 13 [1,3,0,9,11,6,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step360185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185100 : Forces 13 101 12 [1,3,0,9,11,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273179⟩, True.intro⟩, True.intro⟩, step273180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273181 : Forces 13 101 13 [1,3,0,9,0,6,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273182 : Forces 13 101 13 [1,3,12,9,0,6,11,8,10,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step273183 : Forces 13 101 13 [1,3,0,9,12,6,11,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273184 : Forces 13 101 13 [1,3,0,9,0,6,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185101 : Forces 13 101 12 [1,3,0,9,0,6,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273182⟩, True.intro⟩, step273183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185102 : Forces 13 101 12 [1,3,0,9,0,6,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116230 : Forces 13 101 11 [1,3,0,9,0,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185099⟩, True.intro⟩, step185100⟩, True.intro⟩, step185101⟩, True.intro⟩, True.intro⟩, step185102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185103 : Forces 13 101 12 [1,3,0,9,0,6,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185104 : Forces 13 101 12 [1,3,11,9,0,6,0,8,0,10,2,5] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step185105 : Forces 13 101 12 [1,3,0,9,11,6,0,8,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step185106 : Forces 13 101 12 [1,3,0,9,0,6,11,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185107 : Forces 13 101 12 [1,3,0,9,0,6,0,8,11,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116231 : Forces 13 101 11 [1,3,0,9,0,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step185103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185104⟩, True.intro⟩, step185105⟩, True.intro⟩, step185106⟩, True.intro⟩, step185107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62833 : Forces 13 101 10 [1,3,0,9,0,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116227⟩, True.intro⟩, step116228⟩, True.intro⟩, step116229⟩, True.intro⟩, step116230⟩, step116231⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
