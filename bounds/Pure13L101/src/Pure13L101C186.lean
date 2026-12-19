import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24559 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step24560 : Forces 13 101 9 [1,2,8,0,0,6,7,0,0,0,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x32aa64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] ?_
  decide +kernel

theorem step106449 : Forces 13 101 11 [1,2,0,8,0,6,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106450 : Forces 13 101 11 [1,2,10,8,0,6,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172184 : Forces 13 101 12 [1,2,0,8,10,6,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172185 : Forces 13 101 12 [1,2,11,8,10,6,7,0,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step172186 : Forces 13 101 12 [1,2,0,8,10,6,7,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260084 : Forces 13 101 13 [1,2,0,8,10,6,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260085 : Forces 13 101 13 [1,2,12,8,10,6,7,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step260086 : Forces 13 101 13 [1,2,0,8,10,6,7,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step260087 : Forces 13 101 13 [1,2,0,8,10,6,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step172187 : Forces 13 101 12 [1,2,0,8,10,6,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260086⟩, True.intro⟩, step260087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172188 : Forces 13 101 12 [1,2,0,8,10,6,7,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106451 : Forces 13 101 11 [1,2,0,8,10,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172186⟩, step172187⟩, step172188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172189 : Forces 13 101 12 [1,2,0,8,0,6,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172190 : Forces 13 101 12 [1,2,11,8,0,6,7,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step172191 : Forces 13 101 12 [1,2,0,8,11,6,7,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step260088 : Forces 13 101 13 [1,2,0,8,0,6,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260089 : Forces 13 101 13 [1,2,12,8,0,6,7,10,11,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step405333 : Forces 13 101 15 [1,2,0,8,12,6,7,10,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405334 : Forces 13 101 15 [1,2,14,8,12,6,7,10,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405335 : Forces 13 101 15 [1,2,0,8,12,6,7,10,11,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step352020 : Forces 13 101 14 [1,2,0,8,12,6,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step405333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260090 : Forces 13 101 13 [1,2,0,8,12,6,7,10,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352020
  decide +kernel

theorem step260091 : Forces 13 101 13 [1,2,0,8,0,6,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172192 : Forces 13 101 12 [1,2,0,8,0,6,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step260088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260089⟩, True.intro⟩, step260090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260092 : Forces 13 101 13 [1,2,0,8,0,6,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260093 : Forces 13 101 13 [1,2,12,8,0,6,7,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260094 : Forces 13 101 13 [1,2,0,8,12,6,7,10,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step260095 : Forces 13 101 13 [1,2,0,8,0,6,7,10,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step172193 : Forces 13 101 12 [1,2,0,8,0,6,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step260092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260093⟩, True.intro⟩, step260094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106452 : Forces 13 101 11 [1,2,0,8,0,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172190⟩, True.intro⟩, step172191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172192⟩, step172193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172194 : Forces 13 101 12 [1,2,0,8,0,6,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172195 : Forces 13 101 12 [1,2,11,8,0,6,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260096 : Forces 13 101 13 [1,2,0,8,11,6,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260097 : Forces 13 101 13 [1,2,12,8,11,6,7,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step260098 : Forces 13 101 13 [1,2,0,8,11,6,7,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260099 : Forces 13 101 13 [1,2,0,8,11,6,7,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172196 : Forces 13 101 12 [1,2,0,8,11,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260098⟩, True.intro⟩, step260099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260100 : Forces 13 101 13 [1,2,0,8,0,6,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260101 : Forces 13 101 13 [1,2,12,8,0,6,7,11,10,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step260102 : Forces 13 101 13 [1,2,0,8,12,6,7,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260103 : Forces 13 101 13 [1,2,0,8,0,6,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172197 : Forces 13 101 12 [1,2,0,8,0,6,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step260100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260101⟩, True.intro⟩, step260102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260104 : Forces 13 101 13 [1,2,0,8,0,6,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260105 : Forces 13 101 13 [1,2,12,8,0,6,7,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step260106 : Forces 13 101 13 [1,2,0,8,12,6,7,0,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step405336 : Forces 13 101 15 [1,2,0,8,0,6,7,12,10,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405337 : Forces 13 101 15 [1,2,14,8,0,6,7,12,10,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405338 : Forces 13 101 15 [1,2,0,8,14,6,7,12,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step352021 : Forces 13 101 14 [1,2,0,8,0,6,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step405336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405337⟩, True.intro⟩, step405338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260107 : Forces 13 101 13 [1,2,0,8,0,6,7,12,10,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352021
  decide +kernel

theorem step172198 : Forces 13 101 12 [1,2,0,8,0,6,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step260104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260105⟩, True.intro⟩, step260106⟩, True.intro⟩, True.intro⟩, step260107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106453 : Forces 13 101 11 [1,2,0,8,0,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172195⟩, True.intro⟩, step172196⟩, True.intro⟩, True.intro⟩, step172197⟩, True.intro⟩, step172198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172199 : Forces 13 101 12 [1,2,0,8,0,6,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172200 : Forces 13 101 12 [1,2,11,8,0,6,7,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172201 : Forces 13 101 12 [1,2,0,8,11,6,7,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260108 : Forces 13 101 13 [1,2,0,8,0,6,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260109 : Forces 13 101 13 [1,2,12,8,0,6,7,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260110 : Forces 13 101 13 [1,2,0,8,12,6,7,11,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step405339 : Forces 13 101 15 [1,2,0,8,0,6,7,11,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405340 : Forces 13 101 15 [1,2,14,8,0,6,7,11,12,10,5,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step405341 : Forces 13 101 15 [1,2,0,8,14,6,7,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step352022 : Forces 13 101 14 [1,2,0,8,0,6,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step405339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405340⟩, True.intro⟩, step405341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260111 : Forces 13 101 13 [1,2,0,8,0,6,7,11,12,10,5,4] [] Required := by
  refine advance 5 7 ?_ step352022
  decide +kernel

theorem step172202 : Forces 13 101 12 [1,2,0,8,0,6,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step260108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260109⟩, True.intro⟩, step260110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260112 : Forces 13 101 13 [1,2,0,8,0,6,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260113 : Forces 13 101 13 [1,2,12,8,0,6,7,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260114 : Forces 13 101 13 [1,2,0,8,12,6,7,0,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step260115 : Forces 13 101 13 [1,2,0,8,0,6,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172203 : Forces 13 101 12 [1,2,0,8,0,6,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step260112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260113⟩, True.intro⟩, step260114⟩, True.intro⟩, True.intro⟩, step260115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106454 : Forces 13 101 11 [1,2,0,8,0,6,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step172199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172200⟩, True.intro⟩, step172201⟩, True.intro⟩, True.intro⟩, step172202⟩, step172203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54992 : Forces 13 101 10 [1,2,0,8,0,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106450⟩, True.intro⟩, step106451⟩, True.intro⟩, True.intro⟩, step106452⟩, step106453⟩, step106454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24561 : Forces 13 101 9 [1,2,0,8,0,6,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54992
  decide +kernel

theorem step106455 : Forces 13 101 11 [1,2,0,0,8,6,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106456 : Forces 13 101 11 [1,2,10,0,8,6,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172204 : Forces 13 101 12 [1,2,0,10,8,6,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172205 : Forces 13 101 12 [1,2,11,10,8,6,7,0,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step172206 : Forces 13 101 12 [1,2,0,10,8,6,7,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260116 : Forces 13 101 13 [1,2,0,10,8,6,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260117 : Forces 13 101 13 [1,2,12,10,8,6,7,0,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432712 : Forces 13 101 16 [1,2,0,10,8,6,7,12,11,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432713 : Forces 13 101 16 [1,2,15,10,8,6,7,12,11,0,5,4] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step432714 : Forces 13 101 16 [1,2,0,10,8,6,7,12,11,15,5,4] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step405342 : Forces 13 101 15 [1,2,0,10,8,6,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step432712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352023 : Forces 13 101 14 [1,2,0,10,8,6,7,12,11,0,5,4] [] Required := by
  refine advance 4 6 ?_ step405342
  decide +kernel

theorem step260118 : Forces 13 101 13 [1,2,0,10,8,6,7,12,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352023
  decide +kernel

theorem step260119 : Forces 13 101 13 [1,2,0,10,8,6,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172207 : Forces 13 101 12 [1,2,0,10,8,6,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260118⟩, True.intro⟩, step260119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260120 : Forces 13 101 13 [1,2,0,10,8,6,7,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260121 : Forces 13 101 13 [1,2,12,10,8,6,7,0,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432715 : Forces 13 101 16 [1,2,0,10,8,6,7,12,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432716 : Forces 13 101 16 [1,2,15,10,8,6,7,12,0,11,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step432717 : Forces 13 101 16 [1,2,0,10,8,6,7,12,15,11,5,4] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step405343 : Forces 13 101 15 [1,2,0,10,8,6,7,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step432715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352024 : Forces 13 101 14 [1,2,0,10,8,6,7,12,0,11,5,4] [] Required := by
  refine advance 4 6 ?_ step405343
  decide +kernel

theorem step260122 : Forces 13 101 13 [1,2,0,10,8,6,7,12,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352024
  decide +kernel

theorem step432718 : Forces 13 101 16 [1,2,0,10,8,6,7,0,12,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432719 : Forces 13 101 16 [1,2,15,10,8,6,7,0,12,11,5,4] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step432720 : Forces 13 101 16 [1,2,0,10,8,6,7,15,12,11,5,4] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step405344 : Forces 13 101 15 [1,2,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step432718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352025 : Forces 13 101 14 [1,2,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine advance 4 6 ?_ step405344
  decide +kernel

theorem step260123 : Forces 13 101 13 [1,2,0,10,8,6,7,0,12,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352025
  decide +kernel

theorem step172208 : Forces 13 101 12 [1,2,0,10,8,6,7,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260122⟩, step260123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106457 : Forces 13 101 11 [1,2,0,10,8,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172206⟩, step172207⟩, step172208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172209 : Forces 13 101 12 [1,2,0,0,8,6,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172210 : Forces 13 101 12 [1,2,11,0,8,6,7,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260124 : Forces 13 101 13 [1,2,0,11,8,6,7,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260125 : Forces 13 101 13 [1,2,12,11,8,6,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step432721 : Forces 13 101 16 [1,2,0,11,8,6,7,10,12,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432722 : Forces 13 101 16 [1,2,15,11,8,6,7,10,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step432723 : Forces 13 101 16 [1,2,0,11,8,6,7,10,12,15,5,4] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step405345 : Forces 13 101 15 [1,2,0,11,8,6,7,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step432721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352026 : Forces 13 101 14 [1,2,0,11,8,6,7,10,12,0,5,4] [] Required := by
  refine advance 4 6 ?_ step405345
  decide +kernel

theorem step260126 : Forces 13 101 13 [1,2,0,11,8,6,7,10,12,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352026
  decide +kernel

theorem step260127 : Forces 13 101 13 [1,2,0,11,8,6,7,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172211 : Forces 13 101 12 [1,2,0,11,8,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260126⟩, step260127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172212 : Forces 13 101 12 [1,2,0,0,8,6,7,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172213 : Forces 13 101 12 [1,2,0,0,8,6,7,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step106458 : Forces 13 101 11 [1,2,0,0,8,6,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172210⟩, step172211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172212⟩, step172213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172214 : Forces 13 101 12 [1,2,0,0,8,6,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172215 : Forces 13 101 12 [1,2,11,0,8,6,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260128 : Forces 13 101 13 [1,2,0,11,8,6,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260129 : Forces 13 101 13 [1,2,12,11,8,6,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260130 : Forces 13 101 13 [1,2,0,11,8,6,7,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260131 : Forces 13 101 13 [1,2,0,11,8,6,7,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172216 : Forces 13 101 12 [1,2,0,11,8,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260130⟩, True.intro⟩, step260131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172217 : Forces 13 101 12 [1,2,0,0,8,6,7,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172218 : Forces 13 101 12 [1,2,0,0,8,6,7,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106459 : Forces 13 101 11 [1,2,0,0,8,6,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172215⟩, step172216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172217⟩, True.intro⟩, step172218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106460 : Forces 13 101 11 [1,2,0,0,8,6,7,0,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step54993 : Forces 13 101 10 [1,2,0,0,8,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106456⟩, step106457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106458⟩, step106459⟩, step106460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24562 : Forces 13 101 9 [1,2,0,0,8,6,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54993
  decide +kernel

theorem step106461 : Forces 13 101 11 [1,2,0,0,0,6,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106462 : Forces 13 101 11 [1,2,10,0,0,6,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172219 : Forces 13 101 12 [1,2,0,10,0,6,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172220 : Forces 13 101 12 [1,2,11,10,0,6,7,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step172221 : Forces 13 101 12 [1,2,0,10,11,6,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260132 : Forces 13 101 13 [1,2,0,10,0,6,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260133 : Forces 13 101 13 [1,2,12,10,0,6,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405346 : Forces 13 101 15 [1,2,0,10,12,6,7,8,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405347 : Forces 13 101 15 [1,2,14,10,12,6,7,8,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step405348 : Forces 13 101 15 [1,2,0,10,12,6,7,8,11,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step352027 : Forces 13 101 14 [1,2,0,10,12,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step405346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260134 : Forces 13 101 13 [1,2,0,10,12,6,7,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352027
  decide +kernel

theorem step260135 : Forces 13 101 13 [1,2,0,10,0,6,7,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172222 : Forces 13 101 12 [1,2,0,10,0,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260133⟩, True.intro⟩, step260134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260136 : Forces 13 101 13 [1,2,0,10,0,6,7,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260137 : Forces 13 101 13 [1,2,12,10,0,6,7,8,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405349 : Forces 13 101 15 [1,2,0,10,12,6,7,8,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405350 : Forces 13 101 15 [1,2,14,10,12,6,7,8,0,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405351 : Forces 13 101 15 [1,2,0,10,12,6,7,8,14,11,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step352028 : Forces 13 101 14 [1,2,0,10,12,6,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step405349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260138 : Forces 13 101 13 [1,2,0,10,12,6,7,8,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step352028
  decide +kernel

theorem step260139 : Forces 13 101 13 [1,2,0,10,0,6,7,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172223 : Forces 13 101 12 [1,2,0,10,0,6,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step260136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260137⟩, True.intro⟩, step260138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106463 : Forces 13 101 11 [1,2,0,10,0,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172220⟩, True.intro⟩, step172221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172222⟩, step172223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172224 : Forces 13 101 12 [1,2,0,0,10,6,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172225 : Forces 13 101 12 [1,2,11,0,10,6,7,8,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step172226 : Forces 13 101 12 [1,2,0,11,10,6,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step260140 : Forces 13 101 13 [1,2,0,0,10,6,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260141 : Forces 13 101 13 [1,2,12,0,10,6,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405352 : Forces 13 101 15 [1,2,0,12,10,6,7,8,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405353 : Forces 13 101 15 [1,2,14,12,10,6,7,8,11,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step405354 : Forces 13 101 15 [1,2,0,12,10,6,7,8,11,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step352029 : Forces 13 101 14 [1,2,0,12,10,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step405352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260142 : Forces 13 101 13 [1,2,0,12,10,6,7,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352029
  decide +kernel

theorem step260143 : Forces 13 101 13 [1,2,0,0,10,6,7,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172227 : Forces 13 101 12 [1,2,0,0,10,6,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260141⟩, step260142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172228 : Forces 13 101 12 [1,2,0,0,10,6,7,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106464 : Forces 13 101 11 [1,2,0,0,10,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172225⟩, step172226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172227⟩, step172228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172229 : Forces 13 101 12 [1,2,0,0,0,6,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172230 : Forces 13 101 12 [1,2,11,0,0,6,7,8,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260144 : Forces 13 101 13 [1,2,0,11,0,6,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260145 : Forces 13 101 13 [1,2,12,11,0,6,7,8,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step260146 : Forces 13 101 13 [1,2,0,11,12,6,7,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260147 : Forces 13 101 13 [1,2,0,11,0,6,7,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172231 : Forces 13 101 12 [1,2,0,11,0,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step260144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260145⟩, True.intro⟩, step260146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260148 : Forces 13 101 13 [1,2,0,0,11,6,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260149 : Forces 13 101 13 [1,2,12,0,11,6,7,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405355 : Forces 13 101 15 [1,2,0,12,11,6,7,8,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405356 : Forces 13 101 15 [1,2,14,12,11,6,7,8,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step405357 : Forces 13 101 15 [1,2,0,12,11,6,7,8,10,14,5,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step352030 : Forces 13 101 14 [1,2,0,12,11,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step405355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260150 : Forces 13 101 13 [1,2,0,12,11,6,7,8,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352030
  decide +kernel

theorem step260151 : Forces 13 101 13 [1,2,0,0,11,6,7,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step172232 : Forces 13 101 12 [1,2,0,0,11,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step260148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260149⟩, step260150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172233 : Forces 13 101 12 [1,2,0,0,0,6,7,8,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step106465 : Forces 13 101 11 [1,2,0,0,0,6,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172230⟩, step172231⟩, step172232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106466 : Forces 13 101 11 [1,2,0,0,0,6,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54994 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106462⟩, step106463⟩, step106464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106465⟩, step106466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24563 : Forces 13 101 9 [1,2,0,0,0,6,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54994
  decide +kernel

theorem step106467 : Forces 13 101 11 [1,2,0,0,0,6,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106468 : Forces 13 101 11 [1,2,10,0,0,6,7,0,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step172234 : Forces 13 101 12 [1,2,0,10,0,6,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172235 : Forces 13 101 12 [1,2,11,10,0,6,7,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260152 : Forces 13 101 13 [1,2,0,10,11,6,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260153 : Forces 13 101 13 [1,2,12,10,11,6,7,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step260154 : Forces 13 101 13 [1,2,0,10,11,6,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260155 : Forces 13 101 13 [1,2,0,10,11,6,7,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172236 : Forces 13 101 12 [1,2,0,10,11,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260154⟩, True.intro⟩, step260155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260156 : Forces 13 101 13 [1,2,0,10,0,6,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260157 : Forces 13 101 13 [1,2,12,10,0,6,7,11,8,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step260158 : Forces 13 101 13 [1,2,0,10,12,6,7,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260159 : Forces 13 101 13 [1,2,0,10,0,6,7,11,8,12,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step172237 : Forces 13 101 12 [1,2,0,10,0,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260157⟩, True.intro⟩, step260158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260160 : Forces 13 101 13 [1,2,0,10,0,6,7,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260161 : Forces 13 101 13 [1,2,12,10,0,6,7,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step260162 : Forces 13 101 13 [1,2,0,10,12,6,7,0,8,11,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step260163 : Forces 13 101 13 [1,2,0,10,0,6,7,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172238 : Forces 13 101 12 [1,2,0,10,0,6,7,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260161⟩, True.intro⟩, step260162⟩, True.intro⟩, True.intro⟩, step260163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106469 : Forces 13 101 11 [1,2,0,10,0,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172235⟩, True.intro⟩, step172236⟩, True.intro⟩, True.intro⟩, step172237⟩, True.intro⟩, step172238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172239 : Forces 13 101 12 [1,2,0,0,10,6,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172240 : Forces 13 101 12 [1,2,11,0,10,6,7,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260164 : Forces 13 101 13 [1,2,0,11,10,6,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260165 : Forces 13 101 13 [1,2,12,11,10,6,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step260166 : Forces 13 101 13 [1,2,0,11,10,6,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260167 : Forces 13 101 13 [1,2,0,11,10,6,7,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172241 : Forces 13 101 12 [1,2,0,11,10,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260166⟩, True.intro⟩, step260167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260168 : Forces 13 101 13 [1,2,0,0,10,6,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260169 : Forces 13 101 13 [1,2,12,0,10,6,7,11,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405358 : Forces 13 101 15 [1,2,0,12,10,6,7,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405359 : Forces 13 101 15 [1,2,14,12,10,6,7,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step405360 : Forces 13 101 15 [1,2,0,12,10,6,7,11,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step352031 : Forces 13 101 14 [1,2,0,12,10,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step405358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260170 : Forces 13 101 13 [1,2,0,12,10,6,7,11,8,0,5,4] [] Required := by
  refine advance 5 7 ?_ step352031
  decide +kernel

theorem step260171 : Forces 13 101 13 [1,2,0,0,10,6,7,11,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step172242 : Forces 13 101 12 [1,2,0,0,10,6,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260169⟩, step260170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172243 : Forces 13 101 12 [1,2,0,0,10,6,7,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106470 : Forces 13 101 11 [1,2,0,0,10,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172240⟩, step172241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172242⟩, True.intro⟩, step172243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172244 : Forces 13 101 12 [1,2,0,0,0,6,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172245 : Forces 13 101 12 [1,2,11,0,0,6,7,10,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260172 : Forces 13 101 13 [1,2,0,11,0,6,7,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260173 : Forces 13 101 13 [1,2,12,11,0,6,7,10,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step260174 : Forces 13 101 13 [1,2,0,11,12,6,7,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260175 : Forces 13 101 13 [1,2,0,11,0,6,7,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172246 : Forces 13 101 12 [1,2,0,11,0,6,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step260172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260173⟩, True.intro⟩, step260174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172247 : Forces 13 101 12 [1,2,0,0,11,6,7,10,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step172248 : Forces 13 101 12 [1,2,0,0,0,6,7,10,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step106471 : Forces 13 101 11 [1,2,0,0,0,6,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172245⟩, step172246⟩, step172247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172249 : Forces 13 101 12 [1,2,0,0,0,6,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step172250 : Forces 13 101 12 [1,2,11,0,0,6,7,0,8,10,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step260176 : Forces 13 101 13 [1,2,0,11,0,6,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260177 : Forces 13 101 13 [1,2,12,11,0,6,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260178 : Forces 13 101 13 [1,2,0,11,12,6,7,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step260179 : Forces 13 101 13 [1,2,0,11,0,6,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172251 : Forces 13 101 12 [1,2,0,11,0,6,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step260176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260177⟩, True.intro⟩, step260178⟩, True.intro⟩, True.intro⟩, step260179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260180 : Forces 13 101 13 [1,2,0,0,11,6,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step260181 : Forces 13 101 13 [1,2,12,0,11,6,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260182 : Forces 13 101 13 [1,2,0,12,11,6,7,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step260183 : Forces 13 101 13 [1,2,0,0,11,6,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172252 : Forces 13 101 12 [1,2,0,0,11,6,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step260180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260181⟩, step260182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172253 : Forces 13 101 12 [1,2,0,0,0,6,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106472 : Forces 13 101 11 [1,2,0,0,0,6,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172250⟩, step172251⟩, step172252⟩, True.intro⟩, True.intro⟩, step172253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54995 : Forces 13 101 10 [1,2,0,0,0,6,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106468⟩, step106469⟩, step106470⟩, True.intro⟩, True.intro⟩, step106471⟩, True.intro⟩, step106472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24564 : Forces 13 101 9 [1,2,0,0,0,6,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54995
  decide +kernel

theorem step24565 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step11057 : Forces 13 101 8 [1,2,0,0,0,6,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24560⟩, step24561⟩, step24562⟩, True.intro⟩, True.intro⟩, step24563⟩, step24564⟩, step24565⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
