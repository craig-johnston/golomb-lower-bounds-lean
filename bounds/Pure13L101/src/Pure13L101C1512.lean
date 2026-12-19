import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41479 : Forces 13 101 9 [1,5,0,7,0,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step41480 : Forces 13 101 9 [1,5,8,7,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step85795 : Forces 13 101 10 [1,5,0,7,8,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85796 : Forces 13 101 10 [1,5,9,7,8,0,4,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step147051 : Forces 13 101 11 [1,5,0,7,8,9,4,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step147052 : Forces 13 101 11 [1,5,10,7,8,9,4,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step147053 : Forces 13 101 11 [1,5,0,7,8,9,4,10,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147054 : Forces 13 101 11 [1,5,0,7,8,9,4,0,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147055 : Forces 13 101 11 [1,5,0,7,8,9,4,0,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step85797 : Forces 13 101 10 [1,5,0,7,8,9,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step147051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147053⟩, step147054⟩, True.intro⟩, step147055⟩, True.intro⟩
  decide +kernel

theorem step147056 : Forces 13 101 11 [1,5,0,7,8,0,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147057 : Forces 13 101 11 [1,5,10,7,8,0,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147058 : Forces 13 101 11 [1,5,0,7,8,10,4,9,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147059 : Forces 13 101 11 [1,5,0,7,8,0,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147060 : Forces 13 101 11 [1,5,0,7,8,0,4,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step85798 : Forces 13 101 10 [1,5,0,7,8,0,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147057⟩, True.intro⟩, True.intro⟩, step147058⟩, True.intro⟩, True.intro⟩, step147059⟩, True.intro⟩, step147060⟩, True.intro⟩
  decide +kernel

theorem step85799 : Forces 13 101 10 [1,5,0,7,8,0,4,0,9,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step147061 : Forces 13 101 11 [1,5,0,7,8,0,4,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step147062 : Forces 13 101 11 [1,5,10,7,8,0,4,0,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147063 : Forces 13 101 11 [1,5,0,7,8,10,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step147064 : Forces 13 101 11 [1,5,0,7,8,0,4,10,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147065 : Forces 13 101 11 [1,5,0,7,8,0,4,0,10,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step85800 : Forces 13 101 10 [1,5,0,7,8,0,4,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step147061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147062⟩, True.intro⟩, True.intro⟩, step147063⟩, True.intro⟩, step147064⟩, step147065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41481 : Forces 13 101 9 [1,5,0,7,8,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85796⟩, True.intro⟩, True.intro⟩, step85797⟩, True.intro⟩, step85798⟩, step85799⟩, True.intro⟩, step85800⟩, True.intro⟩
  decide +kernel

theorem step85801 : Forces 13 101 10 [1,5,0,7,0,8,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85802 : Forces 13 101 10 [1,5,9,7,0,8,4,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step147066 : Forces 13 101 11 [1,5,0,7,9,8,4,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step147067 : Forces 13 101 11 [1,5,10,7,9,8,4,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step147068 : Forces 13 101 11 [1,5,0,7,9,8,4,10,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147069 : Forces 13 101 11 [1,5,0,7,9,8,4,0,10,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step147070 : Forces 13 101 11 [1,5,0,7,9,8,4,0,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85803 : Forces 13 101 10 [1,5,0,7,9,8,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step147066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147068⟩, step147069⟩, True.intro⟩, step147070⟩, True.intro⟩
  decide +kernel

theorem step147071 : Forces 13 101 11 [1,5,0,7,0,8,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147072 : Forces 13 101 11 [1,5,10,7,0,8,4,9,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step147073 : Forces 13 101 11 [1,5,0,7,10,8,4,9,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147074 : Forces 13 101 11 [1,5,0,7,0,8,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147075 : Forces 13 101 11 [1,5,0,7,0,8,4,9,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85804 : Forces 13 101 10 [1,5,0,7,0,8,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147072⟩, True.intro⟩, step147073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147074⟩, True.intro⟩, step147075⟩, True.intro⟩
  decide +kernel

theorem step85805 : Forces 13 101 10 [1,5,0,7,0,8,4,0,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85806 : Forces 13 101 10 [1,5,0,7,0,8,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41482 : Forces 13 101 9 [1,5,0,7,0,8,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85802⟩, True.intro⟩, step85803⟩, True.intro⟩, True.intro⟩, step85804⟩, step85805⟩, True.intro⟩, step85806⟩, True.intro⟩
  decide +kernel

theorem step85807 : Forces 13 101 10 [1,5,0,7,0,0,4,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85808 : Forces 13 101 10 [1,5,9,7,0,0,4,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147076 : Forces 13 101 11 [1,5,0,7,9,0,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147077 : Forces 13 101 11 [1,5,10,7,9,0,4,8,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step147078 : Forces 13 101 11 [1,5,0,7,9,10,4,8,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147079 : Forces 13 101 11 [1,5,0,7,9,0,4,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147080 : Forces 13 101 11 [1,5,0,7,9,0,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85809 : Forces 13 101 10 [1,5,0,7,9,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147077⟩, True.intro⟩, True.intro⟩, step147078⟩, True.intro⟩, True.intro⟩, step147079⟩, True.intro⟩, step147080⟩, True.intro⟩
  decide +kernel

theorem step147081 : Forces 13 101 11 [1,5,0,7,0,9,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147082 : Forces 13 101 11 [1,5,10,7,0,9,4,8,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step147083 : Forces 13 101 11 [1,5,0,7,10,9,4,8,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147084 : Forces 13 101 11 [1,5,0,7,0,9,4,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147085 : Forces 13 101 11 [1,5,0,7,0,9,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85810 : Forces 13 101 10 [1,5,0,7,0,9,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147082⟩, True.intro⟩, step147083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147084⟩, True.intro⟩, step147085⟩, True.intro⟩
  decide +kernel

theorem step85811 : Forces 13 101 10 [1,5,0,7,0,0,4,8,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step85812 : Forces 13 101 10 [1,5,0,7,0,0,4,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41483 : Forces 13 101 9 [1,5,0,7,0,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85808⟩, True.intro⟩, step85809⟩, step85810⟩, True.intro⟩, True.intro⟩, step85811⟩, True.intro⟩, step85812⟩, True.intro⟩
  decide +kernel

theorem step41484 : Forces 13 101 9 [1,5,0,7,0,0,4,0,8,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e394824418820c2),(834,p 0x64c5a862d254941c79e314824418820c2)] ?_
  decide +kernel

theorem step85813 : Forces 13 101 10 [1,5,0,7,0,0,4,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step85814 : Forces 13 101 10 [1,5,9,7,0,0,4,0,0,3,8,2] [] Required := by
  refine priced 10000 [(714,p 0x32990838f3452902946),(715,p 0x174c841c79a2948),(1428,p 0x134c841c79a2948),(714,p 0x4d121071e294a)] ?_
  decide +kernel

theorem step318481 : Forces 13 101 13 [1,5,0,7,9,0,4,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318482 : Forces 13 101 13 [1,5,12,7,9,0,4,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step318483 : Forces 13 101 13 [1,5,0,7,9,12,4,0,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step318484 : Forces 13 101 13 [1,5,0,7,9,0,4,12,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step424246 : Forces 13 101 15 [1,5,0,7,9,0,4,0,12,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step424247 : Forces 13 101 15 [1,5,14,7,9,0,4,0,12,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x44841c398c)] ?_
  decide +kernel

theorem step424248 : Forces 13 101 15 [1,5,0,7,9,14,4,0,12,3,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step424249 : Forces 13 101 15 [1,5,0,7,9,0,4,14,12,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step387477 : Forces 13 101 14 [1,5,0,7,9,0,4,0,12,3,8,2] [] Required := by
  refine splitGap ?_ step424246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424247⟩, True.intro⟩, True.intro⟩, step424248⟩, True.intro⟩, step424249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318485 : Forces 13 101 13 [1,5,0,7,9,0,4,0,12,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387477
  decide +kernel

theorem step225250 : Forces 13 101 12 [1,5,0,7,9,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318482⟩, True.intro⟩, True.intro⟩, step318483⟩, True.intro⟩, step318484⟩, step318485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147086 : Forces 13 101 11 [1,5,0,7,9,0,4,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225250
  decide +kernel

theorem step85815 : Forces 13 101 10 [1,5,0,7,9,0,4,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147086
  decide +kernel

theorem step85816 : Forces 13 101 10 [1,5,0,7,0,9,4,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85817 : Forces 13 101 10 [1,5,0,7,0,0,4,9,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step85818 : Forces 13 101 10 [1,5,0,7,0,0,4,0,9,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x22420e3cb14a40e18c4)] ?_
  decide +kernel

theorem step41485 : Forces 13 101 9 [1,5,0,7,0,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85814⟩, True.intro⟩, step85815⟩, step85816⟩, True.intro⟩, step85817⟩, step85818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18787 : Forces 13 101 8 [1,5,0,7,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41480⟩, True.intro⟩, step41481⟩, step41482⟩, True.intro⟩, step41483⟩, step41484⟩, True.intro⟩, step41485⟩, True.intro⟩
  decide +kernel

theorem step41486 : Forces 13 101 9 [1,5,0,0,7,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85819 : Forces 13 101 10 [1,5,8,0,7,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85820 : Forces 13 101 10 [1,5,8,9,7,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step85821 : Forces 13 101 10 [1,5,8,0,7,9,4,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step85822 : Forces 13 101 10 [1,5,8,0,7,0,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step85823 : Forces 13 101 10 [1,5,8,0,7,0,4,0,9,3,0,2] [] Required := by
  refine priced 10001 [(1250,p 0x3262d431692a520e44731468a41842082102),(313,p 0x64c5a8890838f1cc5162106),(312,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step85824 : Forces 13 101 10 [1,5,8,0,7,0,4,0,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41487 : Forces 13 101 9 [1,5,8,0,7,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85820⟩, True.intro⟩, step85821⟩, True.intro⟩, step85822⟩, step85823⟩, True.intro⟩, step85824⟩, True.intro⟩
  decide +kernel

theorem step85825 : Forces 13 101 10 [1,5,0,8,7,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85826 : Forces 13 101 10 [1,5,9,8,7,0,4,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step85827 : Forces 13 101 10 [1,5,0,8,7,9,4,0,0,3,0,2] [] Required := by
  refine priced 10001 [(1000,p 0x19316a32a948388418420a2c418820c2),(667,p 0x64c5a8aa2420e24318818c2),(333,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step147087 : Forces 13 101 11 [1,5,0,8,7,0,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147088 : Forces 13 101 11 [1,5,10,8,7,0,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147089 : Forces 13 101 11 [1,5,0,8,7,10,4,9,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147090 : Forces 13 101 11 [1,5,0,8,7,0,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147091 : Forces 13 101 11 [1,5,0,8,7,0,4,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step85828 : Forces 13 101 10 [1,5,0,8,7,0,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147088⟩, True.intro⟩, True.intro⟩, step147089⟩, True.intro⟩, True.intro⟩, step147090⟩, True.intro⟩, step147091⟩, True.intro⟩
  decide +kernel

theorem step85829 : Forces 13 101 10 [1,5,0,8,7,0,4,0,9,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step147092 : Forces 13 101 11 [1,5,0,8,7,0,4,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step147093 : Forces 13 101 11 [1,5,10,8,7,0,4,0,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step147094 : Forces 13 101 11 [1,5,0,8,7,10,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step147095 : Forces 13 101 11 [1,5,0,8,7,0,4,10,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147096 : Forces 13 101 11 [1,5,0,8,7,0,4,0,10,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step85830 : Forces 13 101 10 [1,5,0,8,7,0,4,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step147092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147093⟩, True.intro⟩, True.intro⟩, step147094⟩, True.intro⟩, step147095⟩, step147096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41488 : Forces 13 101 9 [1,5,0,8,7,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85826⟩, True.intro⟩, True.intro⟩, step85827⟩, True.intro⟩, step85828⟩, step85829⟩, True.intro⟩, step85830⟩, True.intro⟩
  decide +kernel

theorem step41489 : Forces 13 101 9 [1,5,0,0,7,8,4,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85831 : Forces 13 101 10 [1,5,0,0,7,0,4,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147097 : Forces 13 101 11 [1,5,9,0,7,0,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147098 : Forces 13 101 11 [1,5,9,10,7,0,4,8,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step147099 : Forces 13 101 11 [1,5,9,0,7,10,4,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147100 : Forces 13 101 11 [1,5,9,0,7,0,4,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step147101 : Forces 13 101 11 [1,5,9,0,7,0,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85832 : Forces 13 101 10 [1,5,9,0,7,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147098⟩, True.intro⟩, step147099⟩, True.intro⟩, True.intro⟩, step147100⟩, True.intro⟩, step147101⟩, True.intro⟩
  decide +kernel

theorem step147102 : Forces 13 101 11 [1,5,0,9,7,0,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147103 : Forces 13 101 11 [1,5,10,9,7,0,4,8,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step147104 : Forces 13 101 11 [1,5,0,9,7,10,4,8,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147105 : Forces 13 101 11 [1,5,0,9,7,0,4,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147106 : Forces 13 101 11 [1,5,0,9,7,0,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85833 : Forces 13 101 10 [1,5,0,9,7,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147103⟩, True.intro⟩, True.intro⟩, step147104⟩, True.intro⟩, True.intro⟩, step147105⟩, True.intro⟩, step147106⟩, True.intro⟩
  decide +kernel

theorem step85834 : Forces 13 101 10 [1,5,0,0,7,9,4,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85835 : Forces 13 101 10 [1,5,0,0,7,0,4,8,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step85836 : Forces 13 101 10 [1,5,0,0,7,0,4,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41490 : Forces 13 101 9 [1,5,0,0,7,0,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85832⟩, step85833⟩, True.intro⟩, step85834⟩, True.intro⟩, True.intro⟩, step85835⟩, True.intro⟩, step85836⟩, True.intro⟩
  decide +kernel

theorem step85837 : Forces 13 101 10 [1,5,0,0,7,0,4,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85838 : Forces 13 101 10 [1,5,9,0,7,0,4,0,8,3,0,2] [] Required := by
  refine priced 10001 [(1250,p 0x3262d431692a520e44731468a41842082102),(313,p 0x64c5a8890838f1cc5162106),(312,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step85839 : Forces 13 101 10 [1,5,0,9,7,0,4,0,8,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step147107 : Forces 13 101 11 [1,5,0,0,7,9,4,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step147108 : Forces 13 101 11 [1,5,10,0,7,9,4,0,8,3,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step147109 : Forces 13 101 11 [1,5,0,10,7,9,4,0,8,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step147110 : Forces 13 101 11 [1,5,0,0,7,9,4,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step147111 : Forces 13 101 11 [1,5,0,0,7,9,4,0,8,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85840 : Forces 13 101 10 [1,5,0,0,7,9,4,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step147107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147108⟩, step147109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147110⟩, True.intro⟩, True.intro⟩, step147111⟩, True.intro⟩
  decide +kernel

theorem step85841 : Forces 13 101 10 [1,5,0,0,7,0,4,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85842 : Forces 13 101 10 [1,5,0,0,7,0,4,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step41491 : Forces 13 101 9 [1,5,0,0,7,0,4,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step85837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85838⟩, step85839⟩, True.intro⟩, step85840⟩, True.intro⟩, step85841⟩, True.intro⟩, True.intro⟩, step85842⟩, True.intro⟩
  decide +kernel

theorem step85843 : Forces 13 101 10 [1,5,0,0,7,0,4,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85844 : Forces 13 101 10 [1,5,9,0,7,0,4,0,0,3,8,2] [] Required := by
  refine priced 10001 [(476,p 0x32990838f1cc5162106),(953,p 0x2a890838f1cc5162106),(476,p 0xaa2420e3c73142908),(2381,p 0x2a89083863182908)] ?_
  decide +kernel

theorem step318486 : Forces 13 101 13 [1,5,0,9,7,0,4,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318487 : Forces 13 101 13 [1,5,12,9,7,0,4,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step318488 : Forces 13 101 13 [1,5,0,9,7,12,4,0,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step318489 : Forces 13 101 13 [1,5,0,9,7,0,4,12,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step424250 : Forces 13 101 15 [1,5,0,9,7,0,4,0,12,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step424251 : Forces 13 101 15 [1,5,14,9,7,0,4,0,12,3,8,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step424252 : Forces 13 101 15 [1,5,0,9,7,14,4,0,12,3,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step424253 : Forces 13 101 15 [1,5,0,9,7,0,4,14,12,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step387478 : Forces 13 101 14 [1,5,0,9,7,0,4,0,12,3,8,2] [] Required := by
  refine splitGap ?_ step424250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424251⟩, True.intro⟩, True.intro⟩, step424252⟩, True.intro⟩, step424253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318490 : Forces 13 101 13 [1,5,0,9,7,0,4,0,12,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387478
  decide +kernel

theorem step225251 : Forces 13 101 12 [1,5,0,9,7,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318487⟩, True.intro⟩, True.intro⟩, step318488⟩, True.intro⟩, step318489⟩, step318490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147112 : Forces 13 101 11 [1,5,0,9,7,0,4,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225251
  decide +kernel

theorem step85845 : Forces 13 101 10 [1,5,0,9,7,0,4,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147112
  decide +kernel

theorem step85846 : Forces 13 101 10 [1,5,0,0,7,9,4,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85847 : Forces 13 101 10 [1,5,0,0,7,0,4,9,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step85848 : Forces 13 101 10 [1,5,0,0,7,0,4,0,9,3,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step41492 : Forces 13 101 9 [1,5,0,0,7,0,4,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85844⟩, step85845⟩, True.intro⟩, step85846⟩, True.intro⟩, step85847⟩, step85848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18788 : Forces 13 101 8 [1,5,0,0,7,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41487⟩, step41488⟩, True.intro⟩, step41489⟩, True.intro⟩, step41490⟩, step41491⟩, True.intro⟩, step41492⟩, True.intro⟩
  decide +kernel

theorem step41493 : Forces 13 101 9 [1,5,0,0,0,7,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step85849 : Forces 13 101 10 [1,5,8,0,0,7,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step85850 : Forces 13 101 10 [1,5,8,9,0,7,4,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85851 : Forces 13 101 10 [1,5,8,0,9,7,4,0,0,3,0,2] [] Required := by
  refine priced 50 [(1,p 0x3262d4659290714830a41478e41862083102),(3,p 0x3262d4655290710830841468c41852082902),(6,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step85852 : Forces 13 101 10 [1,5,8,0,0,7,4,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step85853 : Forces 13 101 10 [1,5,8,0,0,7,4,0,9,3,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x3262d431692a520e21061e68a41842082102),(667,p 0x325ad421081a2108)] ?_
  decide +kernel

theorem step85854 : Forces 13 101 10 [1,5,8,0,0,7,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41494 : Forces 13 101 9 [1,5,8,0,0,7,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85850⟩, step85851⟩, True.intro⟩, True.intro⟩, step85852⟩, step85853⟩, True.intro⟩, step85854⟩, True.intro⟩
  decide +kernel

theorem step85855 : Forces 13 101 10 [1,5,0,8,0,7,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85856 : Forces 13 101 10 [1,5,9,8,0,7,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(192,p 0x3262d465529071483111ca40c51852882942),(962,p 0x64c5a8ca64a0e21061e3148),(769,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step85857 : Forces 13 101 10 [1,5,0,8,9,7,4,0,0,3,0,2] [] Required := by
  refine priced 10001 [(1000,p 0x19316a32a948388418420a2c418820c2),(667,p 0x64c5a8aa2420e24318818c2),(333,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step147113 : Forces 13 101 11 [1,5,0,8,0,7,4,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147114 : Forces 13 101 11 [1,5,10,8,0,7,4,9,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step147115 : Forces 13 101 11 [1,5,0,8,10,7,4,9,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147116 : Forces 13 101 11 [1,5,0,8,0,7,4,9,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147117 : Forces 13 101 11 [1,5,0,8,0,7,4,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85858 : Forces 13 101 10 [1,5,0,8,0,7,4,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step147113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147114⟩, True.intro⟩, step147115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147116⟩, True.intro⟩, step147117⟩, True.intro⟩
  decide +kernel

theorem step85859 : Forces 13 101 10 [1,5,0,8,0,7,4,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step85860 : Forces 13 101 10 [1,5,0,8,0,7,4,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41495 : Forces 13 101 9 [1,5,0,8,0,7,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85856⟩, True.intro⟩, step85857⟩, True.intro⟩, True.intro⟩, step85858⟩, step85859⟩, True.intro⟩, step85860⟩, True.intro⟩
  decide +kernel

theorem step41496 : Forces 13 101 9 [1,5,0,0,8,7,4,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85861 : Forces 13 101 10 [1,5,0,0,0,7,4,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85862 : Forces 13 101 10 [1,5,9,0,0,7,4,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step147118 : Forces 13 101 11 [1,5,0,9,0,7,4,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147119 : Forces 13 101 11 [1,5,10,9,0,7,4,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step147120 : Forces 13 101 11 [1,5,0,9,10,7,4,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step147121 : Forces 13 101 11 [1,5,0,9,0,7,4,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step147122 : Forces 13 101 11 [1,5,0,9,0,7,4,8,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step85863 : Forces 13 101 10 [1,5,0,9,0,7,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step147118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147119⟩, True.intro⟩, step147120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147121⟩, True.intro⟩, step147122⟩, True.intro⟩
  decide +kernel

theorem step85864 : Forces 13 101 10 [1,5,0,0,9,7,4,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85865 : Forces 13 101 10 [1,5,0,0,0,7,4,8,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step85866 : Forces 13 101 10 [1,5,0,0,0,7,4,8,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41497 : Forces 13 101 9 [1,5,0,0,0,7,4,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85862⟩, step85863⟩, step85864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85865⟩, True.intro⟩, step85866⟩, True.intro⟩
  decide +kernel

theorem step41498 : Forces 13 101 9 [1,5,0,0,0,7,4,0,8,3,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step41499 : Forces 13 101 9 [1,5,0,0,0,7,4,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step18789 : Forces 13 101 8 [1,5,0,0,0,7,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41494⟩, step41495⟩, step41496⟩, True.intro⟩, True.intro⟩, step41497⟩, step41498⟩, True.intro⟩, step41499⟩, True.intro⟩
  decide +kernel

end Pure13L101
