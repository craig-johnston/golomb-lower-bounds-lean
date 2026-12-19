import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97472 : Forces 13 101 10 [4,1,0,7,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97473 : Forces 13 101 10 [4,1,9,7,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step163346 : Forces 13 101 11 [4,1,0,7,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step163347 : Forces 13 101 11 [4,1,10,7,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step250136 : Forces 13 101 12 [4,1,0,7,9,10,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step250137 : Forces 13 101 12 [4,1,11,7,9,10,3,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step250138 : Forces 13 101 12 [4,1,0,7,9,10,3,11,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x659312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step250139 : Forces 13 101 12 [4,1,0,7,9,10,3,0,11,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250140 : Forces 13 101 12 [4,1,0,7,9,10,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step163348 : Forces 13 101 11 [4,1,0,7,9,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step250136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250138⟩, step250139⟩, step250140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250141 : Forces 13 101 12 [4,1,0,7,9,0,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250142 : Forces 13 101 12 [4,1,11,7,9,0,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step250143 : Forces 13 101 12 [4,1,0,7,9,11,3,10,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step250144 : Forces 13 101 12 [4,1,0,7,9,0,3,10,11,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347117 : Forces 13 101 13 [4,1,0,7,9,0,3,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347118 : Forces 13 101 13 [4,1,12,7,9,0,3,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step431595 : Forces 13 101 15 [4,1,0,7,9,12,3,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431596 : Forces 13 101 15 [4,1,14,7,9,12,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431597 : Forces 13 101 15 [4,1,0,7,9,12,3,10,14,11,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step402915 : Forces 13 101 14 [4,1,0,7,9,12,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step431595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347119 : Forces 13 101 13 [4,1,0,7,9,12,3,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step402915
  decide +kernel

theorem step347120 : Forces 13 101 13 [4,1,0,7,9,0,3,10,12,11,6,2] [] Required := by
  refine priced 20 [(1,p 0x4c8314418834618828c2),(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step250145 : Forces 13 101 12 [4,1,0,7,9,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step347117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347118⟩, True.intro⟩, True.intro⟩, step347119⟩, True.intro⟩, True.intro⟩, step347120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163349 : Forces 13 101 11 [4,1,0,7,9,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step250141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250142⟩, True.intro⟩, True.intro⟩, step250143⟩, True.intro⟩, True.intro⟩, step250144⟩, step250145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250146 : Forces 13 101 12 [4,1,0,7,9,0,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250147 : Forces 13 101 12 [4,1,11,7,9,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step347121 : Forces 13 101 13 [4,1,0,7,9,11,3,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347122 : Forces 13 101 13 [4,1,12,7,9,11,3,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step347123 : Forces 13 101 13 [4,1,0,7,9,11,3,12,10,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347124 : Forces 13 101 13 [4,1,0,7,9,11,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step250148 : Forces 13 101 12 [4,1,0,7,9,11,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step347121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347123⟩, True.intro⟩, step347124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250149 : Forces 13 101 12 [4,1,0,7,9,0,3,11,10,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347125 : Forces 13 101 13 [4,1,0,7,9,0,3,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347126 : Forces 13 101 13 [4,1,12,7,9,0,3,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step347127 : Forces 13 101 13 [4,1,0,7,9,12,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step347128 : Forces 13 101 13 [4,1,0,7,9,0,3,12,10,11,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step250150 : Forces 13 101 12 [4,1,0,7,9,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step347125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347126⟩, True.intro⟩, True.intro⟩, step347127⟩, True.intro⟩, step347128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163350 : Forces 13 101 11 [4,1,0,7,9,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step250146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250147⟩, True.intro⟩, True.intro⟩, step250148⟩, True.intro⟩, step250149⟩, True.intro⟩, step250150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163351 : Forces 13 101 11 [4,1,0,7,9,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step97474 : Forces 13 101 10 [4,1,0,7,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163347⟩, True.intro⟩, True.intro⟩, step163348⟩, True.intro⟩, step163349⟩, step163350⟩, step163351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163352 : Forces 13 101 11 [4,1,0,7,0,9,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step163353 : Forces 13 101 11 [4,1,10,7,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step163354 : Forces 13 101 11 [4,1,0,7,10,9,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step250151 : Forces 13 101 12 [4,1,0,7,0,9,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250152 : Forces 13 101 12 [4,1,11,7,0,9,3,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step250153 : Forces 13 101 12 [4,1,0,7,11,9,3,10,0,0,6,2] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step431598 : Forces 13 101 15 [4,1,0,7,0,9,3,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step431599 : Forces 13 101 15 [4,1,14,7,0,9,3,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step431600 : Forces 13 101 15 [4,1,0,7,14,9,3,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step431601 : Forces 13 101 15 [4,1,0,7,0,9,3,10,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step402916 : Forces 13 101 14 [4,1,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step431598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431599⟩, True.intro⟩, step431600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347129 : Forces 13 101 13 [4,1,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step402916
  decide +kernel

theorem step250154 : Forces 13 101 12 [4,1,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step347129
  decide +kernel

theorem step431602 : Forces 13 101 15 [4,1,0,7,0,9,3,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step431603 : Forces 13 101 15 [4,1,14,7,0,9,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step444266 : Forces 13 101 16 [4,1,0,7,14,9,3,10,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444267 : Forces 13 101 16 [4,1,15,7,14,9,3,10,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step444268 : Forces 13 101 16 [4,1,0,7,14,9,3,10,15,11,6,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step431604 : Forces 13 101 15 [4,1,0,7,14,9,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step444266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444269 : Forces 13 101 16 [4,1,0,7,0,9,3,10,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step444270 : Forces 13 101 16 [4,1,15,7,0,9,3,10,14,11,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444271 : Forces 13 101 16 [4,1,0,7,15,9,3,10,14,11,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step431605 : Forces 13 101 15 [4,1,0,7,0,9,3,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step444269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444270⟩, True.intro⟩, step444271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402917 : Forces 13 101 14 [4,1,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step431602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431603⟩, True.intro⟩, step431604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347130 : Forces 13 101 13 [4,1,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step402917
  decide +kernel

theorem step250155 : Forces 13 101 12 [4,1,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step347130
  decide +kernel

theorem step163355 : Forces 13 101 11 [4,1,0,7,0,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step250151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250152⟩, True.intro⟩, step250153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250154⟩, step250155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163356 : Forces 13 101 11 [4,1,0,7,0,9,3,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step250156 : Forces 13 101 12 [4,1,0,7,0,9,3,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250157 : Forces 13 101 12 [4,1,11,7,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step250158 : Forces 13 101 12 [4,1,0,7,11,9,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step402918 : Forces 13 101 14 [4,1,0,7,0,9,3,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402919 : Forces 13 101 14 [4,1,13,7,0,9,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step444272 : Forces 13 101 16 [4,1,0,7,13,9,3,11,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444273 : Forces 13 101 16 [4,1,15,7,13,9,3,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step444274 : Forces 13 101 16 [4,1,0,7,13,9,3,11,15,10,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step431606 : Forces 13 101 15 [4,1,0,7,13,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step444272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402920 : Forces 13 101 14 [4,1,0,7,13,9,3,11,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step431606
  decide +kernel

theorem step402921 : Forces 13 101 14 [4,1,0,7,0,9,3,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step347131 : Forces 13 101 13 [4,1,0,7,0,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step402918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402919⟩, True.intro⟩, step402920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250159 : Forces 13 101 12 [4,1,0,7,0,9,3,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step347131
  decide +kernel

theorem step250160 : Forces 13 101 12 [4,1,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163357 : Forces 13 101 11 [4,1,0,7,0,9,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step250156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250157⟩, True.intro⟩, step250158⟩, True.intro⟩, True.intro⟩, step250159⟩, step250160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97475 : Forces 13 101 10 [4,1,0,7,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163353⟩, True.intro⟩, step163354⟩, True.intro⟩, True.intro⟩, step163355⟩, step163356⟩, step163357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163358 : Forces 13 101 11 [4,1,0,7,0,0,3,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163359 : Forces 13 101 11 [4,1,10,7,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step250161 : Forces 13 101 12 [4,1,0,7,10,0,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250162 : Forces 13 101 12 [4,1,11,7,10,0,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250163 : Forces 13 101 12 [4,1,0,7,10,11,3,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250164 : Forces 13 101 12 [4,1,0,7,10,0,3,9,11,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250165 : Forces 13 101 12 [4,1,0,7,10,0,3,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163360 : Forces 13 101 11 [4,1,0,7,10,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step250161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250162⟩, True.intro⟩, True.intro⟩, step250163⟩, True.intro⟩, True.intro⟩, step250164⟩, step250165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250166 : Forces 13 101 12 [4,1,0,7,0,10,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250167 : Forces 13 101 12 [4,1,11,7,0,10,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250168 : Forces 13 101 12 [4,1,0,7,11,10,3,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step431607 : Forces 13 101 15 [4,1,0,7,0,10,3,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step431608 : Forces 13 101 15 [4,1,14,7,0,10,3,9,11,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step444275 : Forces 13 101 16 [4,1,0,7,14,10,3,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step444276 : Forces 13 101 16 [4,1,15,7,14,10,3,9,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step444277 : Forces 13 101 16 [4,1,0,7,14,10,3,9,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step431609 : Forces 13 101 15 [4,1,0,7,14,10,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step444275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431610 : Forces 13 101 15 [4,1,0,7,0,10,3,9,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step402922 : Forces 13 101 14 [4,1,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step431607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431608⟩, True.intro⟩, step431609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347132 : Forces 13 101 13 [4,1,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step402922
  decide +kernel

theorem step250169 : Forces 13 101 12 [4,1,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step347132
  decide +kernel

theorem step431611 : Forces 13 101 15 [4,1,0,7,0,10,3,9,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step431612 : Forces 13 101 15 [4,1,14,7,0,10,3,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step444278 : Forces 13 101 16 [4,1,0,7,14,10,3,9,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444279 : Forces 13 101 16 [4,1,15,7,14,10,3,9,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step444280 : Forces 13 101 16 [4,1,0,7,14,10,3,9,15,11,6,2] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step431613 : Forces 13 101 15 [4,1,0,7,14,10,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step444278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444281 : Forces 13 101 16 [4,1,0,7,0,10,3,9,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step444282 : Forces 13 101 16 [4,1,15,7,0,10,3,9,14,11,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step444283 : Forces 13 101 16 [4,1,0,7,15,10,3,9,14,11,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step431614 : Forces 13 101 15 [4,1,0,7,0,10,3,9,14,11,6,2] [] Required := by
  refine splitGap ?_ step444281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444282⟩, True.intro⟩, step444283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402923 : Forces 13 101 14 [4,1,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step431611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431612⟩, True.intro⟩, step431613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347133 : Forces 13 101 13 [4,1,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step402923
  decide +kernel

theorem step250170 : Forces 13 101 12 [4,1,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step347133
  decide +kernel

theorem step163361 : Forces 13 101 11 [4,1,0,7,0,10,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step250166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250167⟩, True.intro⟩, step250168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250169⟩, step250170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250171 : Forces 13 101 12 [4,1,0,7,0,0,3,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step250172 : Forces 13 101 12 [4,1,11,7,0,0,3,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step250173 : Forces 13 101 12 [4,1,0,7,11,0,3,9,10,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step402924 : Forces 13 101 14 [4,1,0,7,0,11,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step402925 : Forces 13 101 14 [4,1,13,7,0,11,3,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step402926 : Forces 13 101 14 [4,1,0,7,13,11,3,9,10,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402927 : Forces 13 101 14 [4,1,0,7,0,11,3,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step347134 : Forces 13 101 13 [4,1,0,7,0,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step402924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402925⟩, True.intro⟩, step402926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250174 : Forces 13 101 12 [4,1,0,7,0,11,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step347134
  decide +kernel

theorem step250175 : Forces 13 101 12 [4,1,0,7,0,0,3,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163362 : Forces 13 101 11 [4,1,0,7,0,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step250171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250172⟩, True.intro⟩, step250173⟩, step250174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250176 : Forces 13 101 12 [4,1,0,7,0,0,3,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250177 : Forces 13 101 12 [4,1,11,7,0,0,3,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step250178 : Forces 13 101 12 [4,1,0,7,11,0,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step402928 : Forces 13 101 14 [4,1,0,7,0,11,3,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402929 : Forces 13 101 14 [4,1,13,7,0,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step444284 : Forces 13 101 16 [4,1,0,7,13,11,3,9,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444285 : Forces 13 101 16 [4,1,15,7,13,11,3,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step444286 : Forces 13 101 16 [4,1,0,7,13,11,3,9,15,10,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step431615 : Forces 13 101 15 [4,1,0,7,13,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step444284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402930 : Forces 13 101 14 [4,1,0,7,13,11,3,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step431615
  decide +kernel

theorem step402931 : Forces 13 101 14 [4,1,0,7,0,11,3,9,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step347135 : Forces 13 101 13 [4,1,0,7,0,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step402928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402929⟩, True.intro⟩, step402930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250179 : Forces 13 101 12 [4,1,0,7,0,11,3,9,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step347135
  decide +kernel

theorem step250180 : Forces 13 101 12 [4,1,0,7,0,0,3,9,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163363 : Forces 13 101 11 [4,1,0,7,0,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step250176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250177⟩, True.intro⟩, step250178⟩, step250179⟩, True.intro⟩, True.intro⟩, step250180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97476 : Forces 13 101 10 [4,1,0,7,0,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step163358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163359⟩, True.intro⟩, step163360⟩, step163361⟩, True.intro⟩, True.intro⟩, step163362⟩, step163363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163364 : Forces 13 101 11 [4,1,0,7,0,0,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163365 : Forces 13 101 11 [4,1,10,7,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e44f18a40a51852882942),(833,p 0x3252924c941c79a2948),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step250181 : Forces 13 101 12 [4,1,0,7,10,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250182 : Forces 13 101 12 [4,1,11,7,10,0,3,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step347136 : Forces 13 101 13 [4,1,0,7,10,11,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347137 : Forces 13 101 13 [4,1,12,7,10,11,3,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step347138 : Forces 13 101 13 [4,1,0,7,10,11,3,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step347139 : Forces 13 101 13 [4,1,0,7,10,11,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step250183 : Forces 13 101 12 [4,1,0,7,10,11,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step347136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347138⟩, True.intro⟩, step347139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250184 : Forces 13 101 12 [4,1,0,7,10,0,3,11,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250185 : Forces 13 101 12 [4,1,0,7,10,0,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163366 : Forces 13 101 11 [4,1,0,7,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step250181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250182⟩, True.intro⟩, True.intro⟩, step250183⟩, True.intro⟩, step250184⟩, True.intro⟩, step250185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250186 : Forces 13 101 12 [4,1,0,7,0,10,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250187 : Forces 13 101 12 [4,1,11,7,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(147,p 0xc98a493250712830f1ca40a51852882942),(1324,p 0x193149264a0e21061e3148),(147,p 0x192d49264a0e21061e3148),(441,p 0x14a51325071a2948)] ?_
  decide +kernel

theorem step250188 : Forces 13 101 12 [4,1,0,7,11,10,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step347140 : Forces 13 101 13 [4,1,0,7,0,10,3,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347141 : Forces 13 101 13 [4,1,12,7,0,10,3,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step347142 : Forces 13 101 13 [4,1,0,7,12,10,3,11,9,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347143 : Forces 13 101 13 [4,1,0,7,0,10,3,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step250189 : Forces 13 101 12 [4,1,0,7,0,10,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step347140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347141⟩, True.intro⟩, step347142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250190 : Forces 13 101 12 [4,1,0,7,0,10,3,0,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163367 : Forces 13 101 11 [4,1,0,7,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step250186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250187⟩, True.intro⟩, step250188⟩, True.intro⟩, True.intro⟩, step250189⟩, True.intro⟩, step250190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250191 : Forces 13 101 12 [4,1,0,7,0,0,3,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step250192 : Forces 13 101 12 [4,1,11,7,0,0,3,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step250193 : Forces 13 101 12 [4,1,0,7,11,0,3,10,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347144 : Forces 13 101 13 [4,1,0,7,0,11,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347145 : Forces 13 101 13 [4,1,12,7,0,11,3,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step347146 : Forces 13 101 13 [4,1,0,7,12,11,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step347147 : Forces 13 101 13 [4,1,0,7,0,11,3,10,9,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250194 : Forces 13 101 12 [4,1,0,7,0,11,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step347144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347145⟩, True.intro⟩, step347146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250195 : Forces 13 101 12 [4,1,0,7,0,0,3,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163368 : Forces 13 101 11 [4,1,0,7,0,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step250191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250192⟩, True.intro⟩, step250193⟩, step250194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250196 : Forces 13 101 12 [4,1,0,7,0,0,3,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step250197 : Forces 13 101 12 [4,1,11,7,0,0,3,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step250198 : Forces 13 101 12 [4,1,0,7,11,0,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step250199 : Forces 13 101 12 [4,1,0,7,0,11,3,0,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step250200 : Forces 13 101 12 [4,1,0,7,0,0,3,11,9,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163369 : Forces 13 101 11 [4,1,0,7,0,0,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step250196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250197⟩, True.intro⟩, step250198⟩, step250199⟩, True.intro⟩, step250200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97477 : Forces 13 101 10 [4,1,0,7,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163365⟩, True.intro⟩, step163366⟩, step163367⟩, True.intro⟩, step163368⟩, True.intro⟩, step163369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163370 : Forces 13 101 11 [4,1,0,7,0,0,3,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163371 : Forces 13 101 11 [4,1,10,7,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step163372 : Forces 13 101 11 [4,1,0,7,10,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250201 : Forces 13 101 12 [4,1,0,7,0,10,3,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250202 : Forces 13 101 12 [4,1,11,7,0,10,3,0,0,9,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xca64a0e21061e3148),(667,p 0x9a6420e21061e3148)] ?_
  decide +kernel

theorem step347148 : Forces 13 101 13 [4,1,0,7,11,10,3,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step347149 : Forces 13 101 13 [4,1,12,7,11,10,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347150 : Forces 13 101 13 [4,1,0,7,11,10,3,12,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347151 : Forces 13 101 13 [4,1,0,7,11,10,3,0,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step250203 : Forces 13 101 12 [4,1,0,7,11,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step347148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347150⟩, step347151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347152 : Forces 13 101 13 [4,1,0,7,0,10,3,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347153 : Forces 13 101 13 [4,1,12,7,0,10,3,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449130 : Forces 13 101 17 [4,1,0,7,12,10,3,11,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449131 : Forces 13 101 17 [4,1,16,7,12,10,3,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449132 : Forces 13 101 17 [4,1,0,7,12,10,3,11,16,9,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step444287 : Forces 13 101 16 [4,1,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step449130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431616 : Forces 13 101 15 [4,1,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step444287
  decide +kernel

theorem step402932 : Forces 13 101 14 [4,1,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step431616
  decide +kernel

theorem step347154 : Forces 13 101 13 [4,1,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step402932
  decide +kernel

theorem step347155 : Forces 13 101 13 [4,1,0,7,0,10,3,11,12,9,6,2] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step250204 : Forces 13 101 12 [4,1,0,7,0,10,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step347152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347153⟩, True.intro⟩, step347154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250205 : Forces 13 101 12 [4,1,0,7,0,10,3,0,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163373 : Forces 13 101 11 [4,1,0,7,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step250201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250202⟩, True.intro⟩, step250203⟩, True.intro⟩, True.intro⟩, step250204⟩, step250205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250206 : Forces 13 101 12 [4,1,0,7,0,0,3,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250207 : Forces 13 101 12 [4,1,11,7,0,0,3,10,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x1925281293913c52902946),(1,p 0x1525281293913c52902946)] ?_
  decide +kernel

theorem step347156 : Forces 13 101 13 [4,1,0,7,11,0,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347157 : Forces 13 101 13 [4,1,12,7,11,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347158 : Forces 13 101 13 [4,1,0,7,11,12,3,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347159 : Forces 13 101 13 [4,1,0,7,11,0,3,10,12,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x4c8314418834618828c2),(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step250208 : Forces 13 101 12 [4,1,0,7,11,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step347156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347157⟩, True.intro⟩, True.intro⟩, step347158⟩, True.intro⟩, True.intro⟩, step347159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347160 : Forces 13 101 13 [4,1,0,7,0,11,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347161 : Forces 13 101 13 [4,1,12,7,0,11,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449133 : Forces 13 101 17 [4,1,0,7,12,11,3,10,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449134 : Forces 13 101 17 [4,1,16,7,12,11,3,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449135 : Forces 13 101 17 [4,1,0,7,12,11,3,10,16,9,6,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step444288 : Forces 13 101 16 [4,1,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step449133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431617 : Forces 13 101 15 [4,1,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step444288
  decide +kernel

theorem step402933 : Forces 13 101 14 [4,1,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step431617
  decide +kernel

theorem step347162 : Forces 13 101 13 [4,1,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step402933
  decide +kernel

theorem step347163 : Forces 13 101 13 [4,1,0,7,0,11,3,10,12,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250209 : Forces 13 101 12 [4,1,0,7,0,11,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step347160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347161⟩, True.intro⟩, step347162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250210 : Forces 13 101 12 [4,1,0,7,0,0,3,10,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163374 : Forces 13 101 11 [4,1,0,7,0,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step250206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250207⟩, True.intro⟩, step250208⟩, step250209⟩, True.intro⟩, True.intro⟩, step250210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250211 : Forces 13 101 12 [4,1,0,7,0,0,3,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step250212 : Forces 13 101 12 [4,1,11,7,0,0,3,0,10,9,6,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step347164 : Forces 13 101 13 [4,1,0,7,11,0,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347165 : Forces 13 101 13 [4,1,12,7,11,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347166 : Forces 13 101 13 [4,1,0,7,11,12,3,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347167 : Forces 13 101 13 [4,1,0,7,11,0,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step250213 : Forces 13 101 12 [4,1,0,7,11,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step347164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347165⟩, True.intro⟩, True.intro⟩, step347166⟩, True.intro⟩, step347167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250214 : Forces 13 101 12 [4,1,0,7,0,11,3,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step250215 : Forces 13 101 12 [4,1,0,7,0,0,3,11,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163375 : Forces 13 101 11 [4,1,0,7,0,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step250211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250212⟩, True.intro⟩, step250213⟩, step250214⟩, True.intro⟩, step250215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97478 : Forces 13 101 10 [4,1,0,7,0,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163371⟩, True.intro⟩, step163372⟩, step163373⟩, True.intro⟩, step163374⟩, step163375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47562 : Forces 13 101 9 [4,1,0,7,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97473⟩, True.intro⟩, step97474⟩, step97475⟩, True.intro⟩, step97476⟩, step97477⟩, step97478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20755 : Forces 13 101 8 [4,1,0,7,0,0,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47562
  decide +kernel

end Pure13L101
