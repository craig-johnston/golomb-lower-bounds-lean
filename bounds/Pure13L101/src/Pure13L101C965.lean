import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33382 : Forces 13 101 9 [1,3,0,6,0,0,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step33383 : Forces 13 101 9 [1,3,8,6,0,0,7,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step71699 : Forces 13 101 10 [1,3,0,6,8,0,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71700 : Forces 13 101 10 [1,3,9,6,8,0,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step130068 : Forces 13 101 11 [1,3,0,6,8,9,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130069 : Forces 13 101 11 [1,3,10,6,8,9,7,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step130070 : Forces 13 101 11 [1,3,0,6,8,9,7,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step205174 : Forces 13 101 12 [1,3,0,6,8,9,7,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205175 : Forces 13 101 12 [1,3,11,6,8,9,7,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205176 : Forces 13 101 12 [1,3,0,6,8,9,7,11,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205177 : Forces 13 101 12 [1,3,0,6,8,9,7,0,10,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130071 : Forces 13 101 11 [1,3,0,6,8,9,7,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205176⟩, True.intro⟩, True.intro⟩, step205177⟩, True.intro⟩
  decide +kernel

theorem step130072 : Forces 13 101 11 [1,3,0,6,8,9,7,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step71701 : Forces 13 101 10 [1,3,0,6,8,9,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130070⟩, step130071⟩, True.intro⟩, step130072⟩, True.intro⟩
  decide +kernel

theorem step130073 : Forces 13 101 11 [1,3,0,6,8,0,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130074 : Forces 13 101 11 [1,3,10,6,8,0,7,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step205178 : Forces 13 101 12 [1,3,0,6,8,10,7,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205179 : Forces 13 101 12 [1,3,11,6,8,10,7,9,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205180 : Forces 13 101 12 [1,3,0,6,8,10,7,9,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205181 : Forces 13 101 12 [1,3,0,6,8,10,7,9,0,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130075 : Forces 13 101 11 [1,3,0,6,8,10,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205180⟩, True.intro⟩, step205181⟩, True.intro⟩
  decide +kernel

theorem step130076 : Forces 13 101 11 [1,3,0,6,8,0,7,9,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step205182 : Forces 13 101 12 [1,3,0,6,8,0,7,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205183 : Forces 13 101 12 [1,3,11,6,8,0,7,9,0,5,10,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step373561 : Forces 13 101 14 [1,3,0,6,8,11,7,9,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step373562 : Forces 13 101 14 [1,3,13,6,8,11,7,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step373563 : Forces 13 101 14 [1,3,0,6,8,11,7,9,13,5,10,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296325 : Forces 13 101 13 [1,3,0,6,8,11,7,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step373561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205184 : Forces 13 101 12 [1,3,0,6,8,11,7,9,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296325
  decide +kernel

theorem step205185 : Forces 13 101 12 [1,3,0,6,8,0,7,9,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130077 : Forces 13 101 11 [1,3,0,6,8,0,7,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step205182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205183⟩, True.intro⟩, True.intro⟩, step205184⟩, True.intro⟩, True.intro⟩, step205185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71702 : Forces 13 101 10 [1,3,0,6,8,0,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130074⟩, True.intro⟩, True.intro⟩, step130075⟩, True.intro⟩, True.intro⟩, step130076⟩, True.intro⟩, step130077⟩, True.intro⟩
  decide +kernel

theorem step71703 : Forces 13 101 10 [1,3,0,6,8,0,7,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71704 : Forces 13 101 10 [1,3,0,6,8,0,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33384 : Forces 13 101 9 [1,3,0,6,8,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71700⟩, True.intro⟩, True.intro⟩, step71701⟩, True.intro⟩, step71702⟩, step71703⟩, True.intro⟩, step71704⟩, True.intro⟩
  decide +kernel

theorem step71705 : Forces 13 101 10 [1,3,0,6,0,8,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step71706 : Forces 13 101 10 [1,3,9,6,0,8,7,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step71707 : Forces 13 101 10 [1,3,0,6,9,8,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130078 : Forces 13 101 11 [1,3,0,6,0,8,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130079 : Forces 13 101 11 [1,3,10,6,0,8,7,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step130080 : Forces 13 101 11 [1,3,0,6,10,8,7,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130081 : Forces 13 101 11 [1,3,0,6,0,8,7,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130082 : Forces 13 101 11 [1,3,0,6,0,8,7,9,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step71708 : Forces 13 101 10 [1,3,0,6,0,8,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130079⟩, True.intro⟩, step130080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130081⟩, True.intro⟩, step130082⟩, True.intro⟩
  decide +kernel

theorem step71709 : Forces 13 101 10 [1,3,0,6,0,8,7,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130083 : Forces 13 101 11 [1,3,0,6,0,8,7,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step130084 : Forces 13 101 11 [1,3,10,6,0,8,7,0,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130085 : Forces 13 101 11 [1,3,0,6,10,8,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296326 : Forces 13 101 13 [1,3,0,6,0,8,7,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296327 : Forces 13 101 13 [1,3,12,6,0,8,7,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step373564 : Forces 13 101 14 [1,3,0,6,12,8,7,10,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step373565 : Forces 13 101 14 [1,3,13,6,12,8,7,10,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step373566 : Forces 13 101 14 [1,3,0,6,12,8,7,10,13,5,9,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step296328 : Forces 13 101 13 [1,3,0,6,12,8,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step373564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296329 : Forces 13 101 13 [1,3,0,6,0,8,7,10,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205186 : Forces 13 101 12 [1,3,0,6,0,8,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296327⟩, True.intro⟩, step296328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130086 : Forces 13 101 11 [1,3,0,6,0,8,7,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205186
  decide +kernel

theorem step130087 : Forces 13 101 11 [1,3,0,6,0,8,7,0,10,5,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step71710 : Forces 13 101 10 [1,3,0,6,0,8,7,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130084⟩, True.intro⟩, step130085⟩, True.intro⟩, True.intro⟩, step130086⟩, step130087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33385 : Forces 13 101 9 [1,3,0,6,0,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71706⟩, True.intro⟩, step71707⟩, True.intro⟩, True.intro⟩, step71708⟩, step71709⟩, True.intro⟩, step71710⟩, True.intro⟩
  decide +kernel

theorem step71711 : Forces 13 101 10 [1,3,0,6,0,0,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step71712 : Forces 13 101 10 [1,3,9,6,0,0,7,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71713 : Forces 13 101 10 [1,3,0,6,9,0,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step130088 : Forces 13 101 11 [1,3,0,6,0,9,7,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130089 : Forces 13 101 11 [1,3,10,6,0,9,7,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step130090 : Forces 13 101 11 [1,3,0,6,10,9,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130091 : Forces 13 101 11 [1,3,0,6,0,9,7,8,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130092 : Forces 13 101 11 [1,3,0,6,0,9,7,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step71714 : Forces 13 101 10 [1,3,0,6,0,9,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130089⟩, True.intro⟩, step130090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130091⟩, True.intro⟩, step130092⟩, True.intro⟩
  decide +kernel

theorem step71715 : Forces 13 101 10 [1,3,0,6,0,0,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130093 : Forces 13 101 11 [1,3,0,6,0,0,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step130094 : Forces 13 101 11 [1,3,10,6,0,0,7,8,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130095 : Forces 13 101 11 [1,3,0,6,10,0,7,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296330 : Forces 13 101 13 [1,3,0,6,0,10,7,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296331 : Forces 13 101 13 [1,3,12,6,0,10,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step373567 : Forces 13 101 14 [1,3,0,6,12,10,7,8,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step373568 : Forces 13 101 14 [1,3,13,6,12,10,7,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step373569 : Forces 13 101 14 [1,3,0,6,12,10,7,8,13,5,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step296332 : Forces 13 101 13 [1,3,0,6,12,10,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step373567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296333 : Forces 13 101 13 [1,3,0,6,0,10,7,8,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205187 : Forces 13 101 12 [1,3,0,6,0,10,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296331⟩, True.intro⟩, step296332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130096 : Forces 13 101 11 [1,3,0,6,0,10,7,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205187
  decide +kernel

theorem step130097 : Forces 13 101 11 [1,3,0,6,0,0,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71716 : Forces 13 101 10 [1,3,0,6,0,0,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130094⟩, True.intro⟩, step130095⟩, step130096⟩, True.intro⟩, True.intro⟩, step130097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33386 : Forces 13 101 9 [1,3,0,6,0,0,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71712⟩, True.intro⟩, step71713⟩, step71714⟩, True.intro⟩, True.intro⟩, step71715⟩, True.intro⟩, step71716⟩, True.intro⟩
  decide +kernel

theorem step71717 : Forces 13 101 10 [1,3,0,6,0,0,7,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71718 : Forces 13 101 10 [1,3,9,6,0,0,7,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130098 : Forces 13 101 11 [1,3,0,6,9,0,7,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130099 : Forces 13 101 11 [1,3,10,6,9,0,7,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step205188 : Forces 13 101 12 [1,3,0,6,9,10,7,0,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205189 : Forces 13 101 12 [1,3,11,6,9,10,7,0,8,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205190 : Forces 13 101 12 [1,3,0,6,9,10,7,11,8,5,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step205191 : Forces 13 101 12 [1,3,0,6,9,10,7,0,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130100 : Forces 13 101 11 [1,3,0,6,9,10,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step205188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205190⟩, True.intro⟩, True.intro⟩, step205191⟩, True.intro⟩
  decide +kernel

theorem step130101 : Forces 13 101 11 [1,3,0,6,9,0,7,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130102 : Forces 13 101 11 [1,3,0,6,9,0,7,0,8,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71719 : Forces 13 101 10 [1,3,0,6,9,0,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130099⟩, True.intro⟩, True.intro⟩, step130100⟩, True.intro⟩, step130101⟩, True.intro⟩, True.intro⟩, step130102⟩, True.intro⟩
  decide +kernel

theorem step71720 : Forces 13 101 10 [1,3,0,6,0,9,7,0,8,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71721 : Forces 13 101 10 [1,3,0,6,0,0,7,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130103 : Forces 13 101 11 [1,3,0,6,0,0,7,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step130104 : Forces 13 101 11 [1,3,10,6,0,0,7,0,8,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130105 : Forces 13 101 11 [1,3,0,6,10,0,7,0,8,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296334 : Forces 13 101 13 [1,3,0,6,0,10,7,0,8,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296335 : Forces 13 101 13 [1,3,12,6,0,10,7,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296336 : Forces 13 101 13 [1,3,0,6,12,10,7,0,8,5,9,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step296337 : Forces 13 101 13 [1,3,0,6,0,10,7,12,8,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205192 : Forces 13 101 12 [1,3,0,6,0,10,7,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step296334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296335⟩, True.intro⟩, step296336⟩, True.intro⟩, True.intro⟩, step296337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130106 : Forces 13 101 11 [1,3,0,6,0,10,7,0,8,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205192
  decide +kernel

theorem step130107 : Forces 13 101 11 [1,3,0,6,0,0,7,10,8,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step71722 : Forces 13 101 10 [1,3,0,6,0,0,7,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130104⟩, True.intro⟩, step130105⟩, step130106⟩, True.intro⟩, step130107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33387 : Forces 13 101 9 [1,3,0,6,0,0,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step71717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71718⟩, True.intro⟩, step71719⟩, step71720⟩, True.intro⟩, step71721⟩, True.intro⟩, True.intro⟩, step71722⟩, True.intro⟩
  decide +kernel

theorem step71723 : Forces 13 101 10 [1,3,0,6,0,0,7,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71724 : Forces 13 101 10 [1,3,9,6,0,0,7,0,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step71725 : Forces 13 101 10 [1,3,0,6,9,0,7,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step205193 : Forces 13 101 12 [1,3,0,6,0,9,7,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205194 : Forces 13 101 12 [1,3,11,6,0,9,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296338 : Forces 13 101 13 [1,3,0,6,11,9,7,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296339 : Forces 13 101 13 [1,3,12,6,11,9,7,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416361 : Forces 13 101 15 [1,3,0,6,11,9,7,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416362 : Forces 13 101 15 [1,3,14,6,11,9,7,12,0,5,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step416363 : Forces 13 101 15 [1,3,0,6,11,9,7,12,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step373570 : Forces 13 101 14 [1,3,0,6,11,9,7,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step416361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296340 : Forces 13 101 13 [1,3,0,6,11,9,7,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373570
  decide +kernel

theorem step296341 : Forces 13 101 13 [1,3,0,6,11,9,7,0,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step205195 : Forces 13 101 12 [1,3,0,6,11,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step296338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296340⟩, step296341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296342 : Forces 13 101 13 [1,3,0,6,0,9,7,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296343 : Forces 13 101 13 [1,3,12,6,0,9,7,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296344 : Forces 13 101 13 [1,3,0,6,12,9,7,11,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296345 : Forces 13 101 13 [1,3,0,6,0,9,7,11,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205196 : Forces 13 101 12 [1,3,0,6,0,9,7,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step296342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296343⟩, True.intro⟩, step296344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205197 : Forces 13 101 12 [1,3,0,6,0,9,7,0,11,5,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130108 : Forces 13 101 11 [1,3,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step205193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205194⟩, True.intro⟩, step205195⟩, True.intro⟩, True.intro⟩, step205196⟩, step205197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71726 : Forces 13 101 10 [1,3,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130108
  decide +kernel

theorem step205198 : Forces 13 101 12 [1,3,0,6,0,0,7,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205199 : Forces 13 101 12 [1,3,11,6,0,0,7,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296346 : Forces 13 101 13 [1,3,0,6,11,0,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296347 : Forces 13 101 13 [1,3,12,6,11,0,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416364 : Forces 13 101 15 [1,3,0,6,11,12,7,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416365 : Forces 13 101 15 [1,3,14,6,11,12,7,9,0,5,8,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step416366 : Forces 13 101 15 [1,3,0,6,11,12,7,9,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373571 : Forces 13 101 14 [1,3,0,6,11,12,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step416364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296348 : Forces 13 101 13 [1,3,0,6,11,12,7,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373571
  decide +kernel

theorem step296349 : Forces 13 101 13 [1,3,0,6,11,0,7,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205200 : Forces 13 101 12 [1,3,0,6,11,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296347⟩, True.intro⟩, True.intro⟩, step296348⟩, True.intro⟩, True.intro⟩, step296349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296350 : Forces 13 101 13 [1,3,0,6,0,11,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296351 : Forces 13 101 13 [1,3,12,6,0,11,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296352 : Forces 13 101 13 [1,3,0,6,12,11,7,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296353 : Forces 13 101 13 [1,3,0,6,0,11,7,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205201 : Forces 13 101 12 [1,3,0,6,0,11,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296351⟩, True.intro⟩, step296352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205202 : Forces 13 101 12 [1,3,0,6,0,0,7,9,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130109 : Forces 13 101 11 [1,3,0,6,0,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step205198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205199⟩, True.intro⟩, step205200⟩, step205201⟩, True.intro⟩, True.intro⟩, step205202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71727 : Forces 13 101 10 [1,3,0,6,0,0,7,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130109
  decide +kernel

theorem step205203 : Forces 13 101 12 [1,3,0,6,0,0,7,0,9,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step205204 : Forces 13 101 12 [1,3,11,6,0,0,7,0,9,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296354 : Forces 13 101 13 [1,3,0,6,11,0,7,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296355 : Forces 13 101 13 [1,3,12,6,11,0,7,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446161 : Forces 13 101 17 [1,3,0,6,11,12,7,0,9,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446162 : Forces 13 101 17 [1,3,16,6,11,12,7,0,9,5,8,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step446163 : Forces 13 101 17 [1,3,0,6,11,12,7,16,9,5,8,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step437294 : Forces 13 101 16 [1,3,0,6,11,12,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step446161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416367 : Forces 13 101 15 [1,3,0,6,11,12,7,0,9,5,8,2] [] Required := by
  refine advance 9 12 ?_ step437294
  decide +kernel

theorem step373572 : Forces 13 101 14 [1,3,0,6,11,12,7,0,9,5,8,2] [] Required := by
  refine advance 8 10 ?_ step416367
  decide +kernel

theorem step296356 : Forces 13 101 13 [1,3,0,6,11,12,7,0,9,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373572
  decide +kernel

theorem step296357 : Forces 13 101 13 [1,3,0,6,11,0,7,12,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205205 : Forces 13 101 12 [1,3,0,6,11,0,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296355⟩, True.intro⟩, True.intro⟩, step296356⟩, True.intro⟩, step296357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296358 : Forces 13 101 13 [1,3,0,6,0,11,7,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296359 : Forces 13 101 13 [1,3,12,6,0,11,7,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296360 : Forces 13 101 13 [1,3,0,6,12,11,7,0,9,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296361 : Forces 13 101 13 [1,3,0,6,0,11,7,12,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205206 : Forces 13 101 12 [1,3,0,6,0,11,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296359⟩, True.intro⟩, step296360⟩, True.intro⟩, True.intro⟩, step296361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205207 : Forces 13 101 12 [1,3,0,6,0,0,7,11,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step130110 : Forces 13 101 11 [1,3,0,6,0,0,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step205203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205204⟩, True.intro⟩, step205205⟩, step205206⟩, True.intro⟩, step205207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71728 : Forces 13 101 10 [1,3,0,6,0,0,7,0,9,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130110
  decide +kernel

theorem step33388 : Forces 13 101 9 [1,3,0,6,0,0,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step71723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71724⟩, True.intro⟩, step71725⟩, step71726⟩, True.intro⟩, step71727⟩, step71728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14711 : Forces 13 101 8 [1,3,0,6,0,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33383⟩, True.intro⟩, step33384⟩, step33385⟩, True.intro⟩, step33386⟩, step33387⟩, True.intro⟩, step33388⟩, True.intro⟩
  decide +kernel

theorem step33389 : Forces 13 101 9 [1,3,0,6,0,0,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step33390 : Forces 13 101 9 [1,3,8,6,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step71729 : Forces 13 101 10 [1,3,0,6,8,0,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step71730 : Forces 13 101 10 [1,3,9,6,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130111 : Forces 13 101 11 [1,3,0,6,8,9,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130112 : Forces 13 101 11 [1,3,10,6,8,9,0,7,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step130113 : Forces 13 101 11 [1,3,0,6,8,9,10,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step130114 : Forces 13 101 11 [1,3,0,6,8,9,0,7,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130115 : Forces 13 101 11 [1,3,0,6,8,9,0,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step71731 : Forces 13 101 10 [1,3,0,6,8,9,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130113⟩, True.intro⟩, step130114⟩, True.intro⟩, step130115⟩, True.intro⟩
  decide +kernel

theorem step130116 : Forces 13 101 11 [1,3,0,6,8,0,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130117 : Forces 13 101 11 [1,3,10,6,8,0,9,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step205208 : Forces 13 101 12 [1,3,0,6,8,10,9,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205209 : Forces 13 101 12 [1,3,11,6,8,10,9,7,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step205210 : Forces 13 101 12 [1,3,0,6,8,10,9,7,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205211 : Forces 13 101 12 [1,3,0,6,8,10,9,7,0,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130118 : Forces 13 101 11 [1,3,0,6,8,10,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205210⟩, True.intro⟩, step205211⟩, True.intro⟩
  decide +kernel

theorem step130119 : Forces 13 101 11 [1,3,0,6,8,0,9,7,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step205212 : Forces 13 101 12 [1,3,0,6,8,0,9,7,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205213 : Forces 13 101 12 [1,3,11,6,8,0,9,7,0,5,10,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step373573 : Forces 13 101 14 [1,3,0,6,8,11,9,7,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step373574 : Forces 13 101 14 [1,3,13,6,8,11,9,7,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step373575 : Forces 13 101 14 [1,3,0,6,8,11,9,7,13,5,10,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step296362 : Forces 13 101 13 [1,3,0,6,8,11,9,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step373573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205214 : Forces 13 101 12 [1,3,0,6,8,11,9,7,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296362
  decide +kernel

theorem step205215 : Forces 13 101 12 [1,3,0,6,8,0,9,7,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130120 : Forces 13 101 11 [1,3,0,6,8,0,9,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step205212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205213⟩, True.intro⟩, True.intro⟩, step205214⟩, True.intro⟩, True.intro⟩, step205215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71732 : Forces 13 101 10 [1,3,0,6,8,0,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130117⟩, True.intro⟩, True.intro⟩, step130118⟩, True.intro⟩, True.intro⟩, step130119⟩, True.intro⟩, step130120⟩, True.intro⟩
  decide +kernel

theorem step71733 : Forces 13 101 10 [1,3,0,6,8,0,0,7,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71734 : Forces 13 101 10 [1,3,0,6,8,0,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33391 : Forces 13 101 9 [1,3,0,6,8,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71730⟩, True.intro⟩, True.intro⟩, step71731⟩, step71732⟩, True.intro⟩, step71733⟩, True.intro⟩, step71734⟩, True.intro⟩
  decide +kernel

theorem step71735 : Forces 13 101 10 [1,3,0,6,0,8,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71736 : Forces 13 101 10 [1,3,9,6,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130121 : Forces 13 101 11 [1,3,0,6,9,8,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130122 : Forces 13 101 11 [1,3,10,6,9,8,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step130123 : Forces 13 101 11 [1,3,0,6,9,8,10,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step130124 : Forces 13 101 11 [1,3,0,6,9,8,0,7,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130125 : Forces 13 101 11 [1,3,0,6,9,8,0,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step71737 : Forces 13 101 10 [1,3,0,6,9,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130123⟩, True.intro⟩, step130124⟩, True.intro⟩, step130125⟩, True.intro⟩
  decide +kernel

theorem step130126 : Forces 13 101 11 [1,3,0,6,0,8,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130127 : Forces 13 101 11 [1,3,10,6,0,8,9,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step130128 : Forces 13 101 11 [1,3,0,6,10,8,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130129 : Forces 13 101 11 [1,3,0,6,0,8,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130130 : Forces 13 101 11 [1,3,0,6,0,8,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71738 : Forces 13 101 10 [1,3,0,6,0,8,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130127⟩, True.intro⟩, step130128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130129⟩, True.intro⟩, step130130⟩, True.intro⟩
  decide +kernel

theorem step71739 : Forces 13 101 10 [1,3,0,6,0,8,0,7,9,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step130131 : Forces 13 101 11 [1,3,0,6,0,8,0,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130132 : Forces 13 101 11 [1,3,10,6,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130133 : Forces 13 101 11 [1,3,0,6,10,8,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296363 : Forces 13 101 13 [1,3,0,6,0,8,10,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296364 : Forces 13 101 13 [1,3,12,6,0,8,10,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296365 : Forces 13 101 13 [1,3,0,6,12,8,10,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296366 : Forces 13 101 13 [1,3,0,6,0,8,10,7,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205216 : Forces 13 101 12 [1,3,0,6,0,8,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step296363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296364⟩, True.intro⟩, step296365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130134 : Forces 13 101 11 [1,3,0,6,0,8,10,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205216
  decide +kernel

theorem step130135 : Forces 13 101 11 [1,3,0,6,0,8,0,7,10,5,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71740 : Forces 13 101 10 [1,3,0,6,0,8,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130132⟩, True.intro⟩, step130133⟩, True.intro⟩, step130134⟩, True.intro⟩, step130135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33392 : Forces 13 101 9 [1,3,0,6,0,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71736⟩, True.intro⟩, step71737⟩, True.intro⟩, step71738⟩, True.intro⟩, step71739⟩, True.intro⟩, step71740⟩, True.intro⟩
  decide +kernel

theorem step71741 : Forces 13 101 10 [1,3,0,6,0,0,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step71742 : Forces 13 101 10 [1,3,9,6,0,0,8,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71743 : Forces 13 101 10 [1,3,0,6,9,0,8,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step130136 : Forces 13 101 11 [1,3,0,6,0,9,8,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130137 : Forces 13 101 11 [1,3,10,6,0,9,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step205217 : Forces 13 101 12 [1,3,0,6,10,9,8,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205218 : Forces 13 101 12 [1,3,11,6,10,9,8,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205219 : Forces 13 101 12 [1,3,0,6,10,9,8,7,11,5,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step205220 : Forces 13 101 12 [1,3,0,6,10,9,8,7,0,5,11,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step130138 : Forces 13 101 11 [1,3,0,6,10,9,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205219⟩, True.intro⟩, step205220⟩, True.intro⟩
  decide +kernel

theorem step130139 : Forces 13 101 11 [1,3,0,6,0,9,8,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130140 : Forces 13 101 11 [1,3,0,6,0,9,8,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71744 : Forces 13 101 10 [1,3,0,6,0,9,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130137⟩, True.intro⟩, step130138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130139⟩, True.intro⟩, step130140⟩, True.intro⟩
  decide +kernel

theorem step71745 : Forces 13 101 10 [1,3,0,6,0,0,8,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130141 : Forces 13 101 11 [1,3,0,6,0,0,8,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step130142 : Forces 13 101 11 [1,3,10,6,0,0,8,7,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130143 : Forces 13 101 11 [1,3,0,6,10,0,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296367 : Forces 13 101 13 [1,3,0,6,0,10,8,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296368 : Forces 13 101 13 [1,3,12,6,0,10,8,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296369 : Forces 13 101 13 [1,3,0,6,12,10,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296370 : Forces 13 101 13 [1,3,0,6,0,10,8,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205221 : Forces 13 101 12 [1,3,0,6,0,10,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step296367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296368⟩, True.intro⟩, step296369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130144 : Forces 13 101 11 [1,3,0,6,0,10,8,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205221
  decide +kernel

theorem step130145 : Forces 13 101 11 [1,3,0,6,0,0,8,7,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71746 : Forces 13 101 10 [1,3,0,6,0,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130142⟩, True.intro⟩, step130143⟩, step130144⟩, True.intro⟩, True.intro⟩, step130145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33393 : Forces 13 101 9 [1,3,0,6,0,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71742⟩, True.intro⟩, step71743⟩, step71744⟩, True.intro⟩, True.intro⟩, step71745⟩, True.intro⟩, step71746⟩, True.intro⟩
  decide +kernel

theorem step33394 : Forces 13 101 9 [1,3,0,6,0,0,0,7,8,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step71747 : Forces 13 101 10 [1,3,0,6,0,0,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step71748 : Forces 13 101 10 [1,3,9,6,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step71749 : Forces 13 101 10 [1,3,0,6,9,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step205222 : Forces 13 101 12 [1,3,0,6,0,9,0,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205223 : Forces 13 101 12 [1,3,11,6,0,9,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296371 : Forces 13 101 13 [1,3,0,6,11,9,0,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296372 : Forces 13 101 13 [1,3,12,6,11,9,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416368 : Forces 13 101 15 [1,3,0,6,11,9,12,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416369 : Forces 13 101 15 [1,3,14,6,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step416370 : Forces 13 101 15 [1,3,0,6,11,9,12,7,14,5,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step373576 : Forces 13 101 14 [1,3,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296373 : Forces 13 101 13 [1,3,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373576
  decide +kernel

theorem step296374 : Forces 13 101 13 [1,3,0,6,11,9,0,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205224 : Forces 13 101 12 [1,3,0,6,11,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296373⟩, True.intro⟩, step296374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296375 : Forces 13 101 13 [1,3,0,6,0,9,11,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296376 : Forces 13 101 13 [1,3,12,6,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296377 : Forces 13 101 13 [1,3,0,6,12,9,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296378 : Forces 13 101 13 [1,3,0,6,0,9,11,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205225 : Forces 13 101 12 [1,3,0,6,0,9,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296376⟩, True.intro⟩, step296377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205226 : Forces 13 101 12 [1,3,0,6,0,9,0,7,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step130146 : Forces 13 101 11 [1,3,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step205222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205223⟩, True.intro⟩, step205224⟩, True.intro⟩, step205225⟩, True.intro⟩, step205226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71750 : Forces 13 101 10 [1,3,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130146
  decide +kernel

theorem step205227 : Forces 13 101 12 [1,3,0,6,0,0,9,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205228 : Forces 13 101 12 [1,3,11,6,0,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296379 : Forces 13 101 13 [1,3,0,6,11,0,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296380 : Forces 13 101 13 [1,3,12,6,11,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416371 : Forces 13 101 15 [1,3,0,6,11,12,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416372 : Forces 13 101 15 [1,3,14,6,11,12,9,7,0,5,8,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step416373 : Forces 13 101 15 [1,3,0,6,11,12,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373577 : Forces 13 101 14 [1,3,0,6,11,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296381 : Forces 13 101 13 [1,3,0,6,11,12,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373577
  decide +kernel

theorem step296382 : Forces 13 101 13 [1,3,0,6,11,0,9,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205229 : Forces 13 101 12 [1,3,0,6,11,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296380⟩, True.intro⟩, True.intro⟩, step296381⟩, True.intro⟩, True.intro⟩, step296382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296383 : Forces 13 101 13 [1,3,0,6,0,11,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296384 : Forces 13 101 13 [1,3,12,6,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416374 : Forces 13 101 15 [1,3,0,6,12,11,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416375 : Forces 13 101 15 [1,3,14,6,12,11,9,7,0,5,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step416376 : Forces 13 101 15 [1,3,0,6,12,11,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373578 : Forces 13 101 14 [1,3,0,6,12,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296385 : Forces 13 101 13 [1,3,0,6,12,11,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373578
  decide +kernel

theorem step296386 : Forces 13 101 13 [1,3,0,6,0,11,9,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205230 : Forces 13 101 12 [1,3,0,6,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296384⟩, True.intro⟩, step296385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205231 : Forces 13 101 12 [1,3,0,6,0,0,9,7,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130147 : Forces 13 101 11 [1,3,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step205227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205228⟩, True.intro⟩, step205229⟩, step205230⟩, True.intro⟩, True.intro⟩, step205231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71751 : Forces 13 101 10 [1,3,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130147
  decide +kernel

theorem step71752 : Forces 13 101 10 [1,3,0,6,0,0,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step33395 : Forces 13 101 9 [1,3,0,6,0,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step71747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71748⟩, True.intro⟩, step71749⟩, step71750⟩, step71751⟩, True.intro⟩, step71752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14712 : Forces 13 101 8 [1,3,0,6,0,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33390⟩, True.intro⟩, step33391⟩, step33392⟩, step33393⟩, True.intro⟩, step33394⟩, True.intro⟩, step33395⟩, True.intro⟩
  decide +kernel

end Pure13L101
