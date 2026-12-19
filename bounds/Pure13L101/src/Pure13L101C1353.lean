import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38883 : Forces 13 101 9 [1,4,0,0,0,0,6,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step38884 : Forces 13 101 9 [1,4,8,0,0,0,6,3,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94940a49c8a258a41842082102),(2,p 0x18b5894a46962108)] ?_
  decide +kernel

theorem step142095 : Forces 13 101 11 [1,4,0,8,0,0,6,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step142096 : Forces 13 101 11 [1,4,10,8,0,0,6,3,0,7,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step220067 : Forces 13 101 12 [1,4,0,8,10,0,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220068 : Forces 13 101 12 [1,4,11,8,10,0,6,3,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220069 : Forces 13 101 12 [1,4,0,8,10,11,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step220070 : Forces 13 101 12 [1,4,0,8,10,0,6,3,11,7,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step220071 : Forces 13 101 12 [1,4,0,8,10,0,6,3,0,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step142097 : Forces 13 101 11 [1,4,0,8,10,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220068⟩, True.intro⟩, True.intro⟩, step220069⟩, True.intro⟩, True.intro⟩, step220070⟩, True.intro⟩, step220071⟩, True.intro⟩
  decide +kernel

theorem step220072 : Forces 13 101 12 [1,4,0,8,0,10,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step220073 : Forces 13 101 12 [1,4,11,8,0,10,6,3,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step220074 : Forces 13 101 12 [1,4,0,8,11,10,6,3,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step220075 : Forces 13 101 12 [1,4,0,8,0,10,6,3,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step313302 : Forces 13 101 13 [1,4,0,8,0,10,6,3,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313303 : Forces 13 101 13 [1,4,12,8,0,10,6,3,0,7,11,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step313304 : Forces 13 101 13 [1,4,0,8,12,10,6,3,0,7,11,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313305 : Forces 13 101 13 [1,4,0,8,0,10,6,3,12,7,11,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step220076 : Forces 13 101 12 [1,4,0,8,0,10,6,3,0,7,11,2] [] Required := by
  refine splitGap ?_ step313302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313303⟩, True.intro⟩, step313304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142098 : Forces 13 101 11 [1,4,0,8,0,10,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220073⟩, True.intro⟩, step220074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220075⟩, True.intro⟩, step220076⟩, True.intro⟩
  decide +kernel

theorem step142099 : Forces 13 101 11 [1,4,0,8,0,0,6,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step220077 : Forces 13 101 12 [1,4,0,8,0,0,6,3,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220078 : Forces 13 101 12 [1,4,11,8,0,0,6,3,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step220079 : Forces 13 101 12 [1,4,0,8,11,0,6,3,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step220080 : Forces 13 101 12 [1,4,0,8,0,11,6,3,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step220081 : Forces 13 101 12 [1,4,0,8,0,0,6,3,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142100 : Forces 13 101 11 [1,4,0,8,0,0,6,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step220077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220078⟩, True.intro⟩, step220079⟩, step220080⟩, True.intro⟩, True.intro⟩, step220081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81426 : Forces 13 101 10 [1,4,0,8,0,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142096⟩, True.intro⟩, step142097⟩, step142098⟩, True.intro⟩, True.intro⟩, step142099⟩, True.intro⟩, step142100⟩, True.intro⟩
  decide +kernel

theorem step38885 : Forces 13 101 9 [1,4,0,8,0,0,6,3,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step81426
  decide +kernel

theorem step142101 : Forces 13 101 11 [1,4,0,0,8,0,6,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220082 : Forces 13 101 12 [1,4,10,0,8,0,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220083 : Forces 13 101 12 [1,4,10,11,8,0,6,3,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220084 : Forces 13 101 12 [1,4,10,0,8,11,6,3,0,7,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step220085 : Forces 13 101 12 [1,4,10,0,8,0,6,3,11,7,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step313306 : Forces 13 101 13 [1,4,10,0,8,0,6,3,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step313307 : Forces 13 101 13 [1,4,10,12,8,0,6,3,0,7,11,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step313308 : Forces 13 101 13 [1,4,10,0,8,12,6,3,0,7,11,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step313309 : Forces 13 101 13 [1,4,10,0,8,0,6,3,12,7,11,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step220086 : Forces 13 101 12 [1,4,10,0,8,0,6,3,0,7,11,2] [] Required := by
  refine splitGap ?_ step313306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313307⟩, True.intro⟩, step313308⟩, True.intro⟩, True.intro⟩, step313309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142102 : Forces 13 101 11 [1,4,10,0,8,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220083⟩, True.intro⟩, step220084⟩, True.intro⟩, True.intro⟩, step220085⟩, True.intro⟩, step220086⟩, True.intro⟩
  decide +kernel

theorem step220087 : Forces 13 101 12 [1,4,0,10,8,0,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220088 : Forces 13 101 12 [1,4,11,10,8,0,6,3,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220089 : Forces 13 101 12 [1,4,0,10,8,11,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step220090 : Forces 13 101 12 [1,4,0,10,8,0,6,3,11,7,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step220091 : Forces 13 101 12 [1,4,0,10,8,0,6,3,0,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step142103 : Forces 13 101 11 [1,4,0,10,8,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220088⟩, True.intro⟩, True.intro⟩, step220089⟩, True.intro⟩, True.intro⟩, step220090⟩, True.intro⟩, step220091⟩, True.intro⟩
  decide +kernel

theorem step220092 : Forces 13 101 12 [1,4,0,0,8,10,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step220093 : Forces 13 101 12 [1,4,11,0,8,10,6,3,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step220094 : Forces 13 101 12 [1,4,0,11,8,10,6,3,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step220095 : Forces 13 101 12 [1,4,0,0,8,10,6,3,11,7,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step220096 : Forces 13 101 12 [1,4,0,0,8,10,6,3,0,7,11,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step142104 : Forces 13 101 11 [1,4,0,0,8,10,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220093⟩, step220094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220095⟩, True.intro⟩, step220096⟩, True.intro⟩
  decide +kernel

theorem step142105 : Forces 13 101 11 [1,4,0,0,8,0,6,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step220097 : Forces 13 101 12 [1,4,0,0,8,0,6,3,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383961 : Forces 13 101 14 [1,4,11,0,8,0,6,3,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421916 : Forces 13 101 15 [1,4,11,13,8,0,6,3,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421917 : Forces 13 101 15 [1,4,11,13,8,14,6,3,0,7,10,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step421918 : Forces 13 101 15 [1,4,11,13,8,0,6,3,14,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step383962 : Forces 13 101 14 [1,4,11,13,8,0,6,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step421916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421917⟩, True.intro⟩, True.intro⟩, step421918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383963 : Forces 13 101 14 [1,4,11,0,8,13,6,3,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step383964 : Forces 13 101 14 [1,4,11,0,8,0,6,3,13,7,10,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step313310 : Forces 13 101 13 [1,4,11,0,8,0,6,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step383961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383962⟩, True.intro⟩, step383963⟩, True.intro⟩, True.intro⟩, step383964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220098 : Forces 13 101 12 [1,4,11,0,8,0,6,3,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step313310
  decide +kernel

theorem step220099 : Forces 13 101 12 [1,4,0,11,8,0,6,3,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step220100 : Forces 13 101 12 [1,4,0,0,8,11,6,3,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step220101 : Forces 13 101 12 [1,4,0,0,8,0,6,3,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142106 : Forces 13 101 11 [1,4,0,0,8,0,6,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step220097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220098⟩, step220099⟩, True.intro⟩, step220100⟩, True.intro⟩, True.intro⟩, step220101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81427 : Forces 13 101 10 [1,4,0,0,8,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142102⟩, step142103⟩, True.intro⟩, step142104⟩, True.intro⟩, True.intro⟩, step142105⟩, True.intro⟩, step142106⟩, True.intro⟩
  decide +kernel

theorem step38886 : Forces 13 101 9 [1,4,0,0,8,0,6,3,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step81427
  decide +kernel

theorem step142107 : Forces 13 101 11 [1,4,0,0,0,8,6,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step142108 : Forces 13 101 11 [1,4,10,0,0,8,6,3,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step220102 : Forces 13 101 12 [1,4,0,10,0,8,6,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step220103 : Forces 13 101 12 [1,4,11,10,0,8,6,3,0,7,0,2] [] Required := by
  refine priced 10003 [(132,p 0x19316a2a5250292712931120a40a51852882942),(1447,p 0x19316a2a525025271e2948),(921,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step220104 : Forces 13 101 12 [1,4,0,10,11,8,6,3,0,7,0,2] [] Required := by
  refine priced 10008 [(333,p 0x19316a326250312718930a494524844818840c2),(223,p 0xc98b519312818938a4984a4a44818840c2)] ?_
  decide +kernel

theorem step220105 : Forces 13 101 12 [1,4,0,10,0,8,6,3,11,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step313311 : Forces 13 101 13 [1,4,0,10,0,8,6,3,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313312 : Forces 13 101 13 [1,4,12,10,0,8,6,3,0,7,11,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step313313 : Forces 13 101 13 [1,4,0,10,12,8,6,3,0,7,11,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step313314 : Forces 13 101 13 [1,4,0,10,0,8,6,3,12,7,11,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step220106 : Forces 13 101 12 [1,4,0,10,0,8,6,3,0,7,11,2] [] Required := by
  refine splitGap ?_ step313311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313312⟩, True.intro⟩, step313313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142109 : Forces 13 101 11 [1,4,0,10,0,8,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220103⟩, True.intro⟩, step220104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220105⟩, True.intro⟩, step220106⟩, True.intro⟩
  decide +kernel

theorem step142110 : Forces 13 101 11 [1,4,0,0,10,8,6,3,0,7,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142111 : Forces 13 101 11 [1,4,0,0,0,8,6,3,10,7,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step142112 : Forces 13 101 11 [1,4,0,0,0,8,6,3,0,7,10,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step81428 : Forces 13 101 10 [1,4,0,0,0,8,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142108⟩, step142109⟩, step142110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142111⟩, True.intro⟩, step142112⟩, True.intro⟩
  decide +kernel

theorem step38887 : Forces 13 101 9 [1,4,0,0,0,8,6,3,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step81428
  decide +kernel

theorem step38888 : Forces 13 101 9 [1,4,0,0,0,0,6,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step220107 : Forces 13 101 12 [1,4,0,0,0,0,6,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step220108 : Forces 13 101 12 [1,4,11,0,0,0,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313315 : Forces 13 101 13 [1,4,0,11,0,0,6,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313316 : Forces 13 101 13 [1,4,12,11,0,0,6,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383965 : Forces 13 101 14 [1,4,0,11,12,0,6,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383966 : Forces 13 101 14 [1,4,13,11,12,0,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421919 : Forces 13 101 15 [1,4,0,11,12,13,6,3,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421920 : Forces 13 101 15 [1,4,14,11,12,13,6,3,0,7,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step421921 : Forces 13 101 15 [1,4,0,11,12,13,6,3,14,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383967 : Forces 13 101 14 [1,4,0,11,12,13,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step421919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383968 : Forces 13 101 14 [1,4,0,11,12,0,6,3,13,7,8,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step313317 : Forces 13 101 13 [1,4,0,11,12,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383966⟩, True.intro⟩, True.intro⟩, step383967⟩, True.intro⟩, True.intro⟩, step383968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383969 : Forces 13 101 14 [1,4,0,11,0,12,6,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383970 : Forces 13 101 14 [1,4,13,11,0,12,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421922 : Forces 13 101 15 [1,4,0,11,13,12,6,3,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421923 : Forces 13 101 15 [1,4,14,11,13,12,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step421924 : Forces 13 101 15 [1,4,0,11,13,12,6,3,14,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383971 : Forces 13 101 14 [1,4,0,11,13,12,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step421922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383972 : Forces 13 101 14 [1,4,0,11,0,12,6,3,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step313318 : Forces 13 101 13 [1,4,0,11,0,12,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383970⟩, True.intro⟩, step383971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313319 : Forces 13 101 13 [1,4,0,11,0,0,6,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220109 : Forces 13 101 12 [1,4,0,11,0,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step313315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313316⟩, True.intro⟩, step313317⟩, step313318⟩, True.intro⟩, True.intro⟩, step313319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313320 : Forces 13 101 13 [1,4,0,0,11,0,6,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313321 : Forces 13 101 13 [1,4,12,0,11,0,6,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383973 : Forces 13 101 14 [1,4,0,12,11,0,6,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383974 : Forces 13 101 14 [1,4,13,12,11,0,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421925 : Forces 13 101 15 [1,4,0,12,11,13,6,3,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421926 : Forces 13 101 15 [1,4,14,12,11,13,6,3,0,7,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step421927 : Forces 13 101 15 [1,4,0,12,11,13,6,3,14,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383975 : Forces 13 101 14 [1,4,0,12,11,13,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step421925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383976 : Forces 13 101 14 [1,4,0,12,11,0,6,3,13,7,8,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step313322 : Forces 13 101 13 [1,4,0,12,11,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383974⟩, True.intro⟩, True.intro⟩, step383975⟩, True.intro⟩, True.intro⟩, step383976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383977 : Forces 13 101 14 [1,4,0,0,11,12,6,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step383978 : Forces 13 101 14 [1,4,13,0,11,12,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421928 : Forces 13 101 15 [1,4,0,13,11,12,6,3,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421929 : Forces 13 101 15 [1,4,14,13,11,12,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step421930 : Forces 13 101 15 [1,4,0,13,11,12,6,3,14,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383979 : Forces 13 101 14 [1,4,0,13,11,12,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step421928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383980 : Forces 13 101 14 [1,4,0,0,11,12,6,3,13,7,8,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step313323 : Forces 13 101 13 [1,4,0,0,11,12,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383978⟩, step383979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313324 : Forces 13 101 13 [1,4,0,0,11,0,6,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220110 : Forces 13 101 12 [1,4,0,0,11,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step313320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313321⟩, step313322⟩, True.intro⟩, step313323⟩, True.intro⟩, True.intro⟩, step313324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220111 : Forces 13 101 12 [1,4,0,0,0,11,6,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220112 : Forces 13 101 12 [1,4,0,0,0,0,6,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step142113 : Forces 13 101 11 [1,4,0,0,0,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220108⟩, step220109⟩, step220110⟩, step220111⟩, True.intro⟩, True.intro⟩, step220112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81429 : Forces 13 101 10 [1,4,0,0,0,0,6,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142113
  decide +kernel

theorem step38889 : Forces 13 101 9 [1,4,0,0,0,0,6,3,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step81429
  decide +kernel

theorem step17440 : Forces 13 101 8 [1,4,0,0,0,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38884⟩, step38885⟩, step38886⟩, step38887⟩, True.intro⟩, True.intro⟩, step38888⟩, True.intro⟩, step38889⟩, True.intro⟩
  decide +kernel

theorem step17441 : Forces 13 101 8 [1,4,0,0,0,0,6,3,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step17442 : Forces 13 101 8 [1,4,0,0,0,0,0,3,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step17443 : Forces 13 101 8 [1,4,7,0,0,0,0,3,6,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0xcb2629231482a9a268c41852082902),(333,p 0xcb2629231482a9a268a41842082102),(1000,p 0x316b1e6962108)] ?_
  decide +kernel

theorem step38890 : Forces 13 101 9 [1,4,0,7,0,0,0,3,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step38891 : Forces 13 101 9 [1,4,8,7,0,0,0,3,6,0,0,2] [] Required := by
  refine priced 9998 [(256,p 0x659314918a41555320a40c51862883142),(641,p 0x659314918a4134cd18a40a51852882942),(1411,p 0x64a52889a294a)] ?_
  decide +kernel

theorem step38892 : Forces 13 101 9 [1,4,0,7,8,0,0,3,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step38893 : Forces 13 101 9 [1,4,0,7,0,8,0,3,6,0,0,2] [] Required := by
  refine priced 10000 [(571,p 0x659314918a41524e622394834518828c2),(286,p 0x659314918a41524e62231482c518828c2),(286,p 0x659294914a41324e61a314824418820c2),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step38894 : Forces 13 101 9 [1,4,0,7,0,0,8,3,6,0,0,2] [] Required := by
  refine priced 9999 [(474,p 0x659314918a40c51caa6414834518828c2),(219,p 0x659314918a40c51c9a239482c518828c2),(110,p 0x32c94a48a52099a294824418820c2),(657,p 0x64a528796294824318818c2),(1314,p 0x5ad6)] ?_
  decide +kernel

theorem step38895 : Forces 13 101 9 [1,4,0,7,0,0,0,3,6,8,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step38896 : Forces 13 101 9 [1,4,0,7,0,0,0,3,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a9a231482c518828c2),(1,p 0xf34529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step17444 : Forces 13 101 8 [1,4,0,7,0,0,0,3,6,0,0,2] [] Required := by
  refine splitGap ?_ step38890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38891⟩, True.intro⟩, step38892⟩, step38893⟩, step38894⟩, True.intro⟩, True.intro⟩, step38895⟩, step38896⟩, True.intro⟩
  decide +kernel

theorem step17445 : Forces 13 101 8 [1,4,0,0,7,0,0,3,6,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step38897 : Forces 13 101 9 [1,4,0,0,0,7,0,3,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step38898 : Forces 13 101 9 [1,4,8,0,0,7,0,3,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a41524e62268c41852082902),(834,p 0x32529420e7162108),(833,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step38899 : Forces 13 101 9 [1,4,0,8,0,7,0,3,6,0,0,2] [] Required := by
  refine priced 10000 [(571,p 0x659314918a41524e622394834518828c2),(286,p 0x659314918a41524e62231482c518828c2),(286,p 0x659294914a41324e61a314824418820c2),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step38900 : Forces 13 101 9 [1,4,0,0,8,7,0,3,6,0,0,2] [] Required := by
  refine priced 10000 [(111,p 0x659314918a41524e612729134618830c2),(111,p 0x659314918a41524e612728d34618830c2),(667,p 0x659314918a41524e612728d2c518828c2),(111,p 0x659314918a41324e610728d2c518828c2),(111,p 0xc94a5091c318818c2)] ?_
  decide +kernel

theorem step38901 : Forces 13 101 9 [1,4,0,0,0,7,8,3,6,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step38902 : Forces 13 101 9 [1,4,0,0,0,7,0,3,6,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step220113 : Forces 13 101 12 [1,4,0,0,0,7,0,3,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step313325 : Forces 13 101 13 [1,4,11,0,0,7,0,3,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step383981 : Forces 13 101 14 [1,4,11,12,0,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step421931 : Forces 13 101 15 [1,4,11,12,13,7,0,3,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421932 : Forces 13 101 15 [1,4,11,12,13,7,14,3,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step421933 : Forces 13 101 15 [1,4,11,12,13,7,0,3,6,14,8,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step383982 : Forces 13 101 14 [1,4,11,12,13,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step421931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421932⟩, True.intro⟩, True.intro⟩, step421933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383983 : Forces 13 101 14 [1,4,11,12,0,7,13,3,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383984 : Forces 13 101 14 [1,4,11,12,0,7,0,3,6,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step313326 : Forces 13 101 13 [1,4,11,12,0,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step383981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383982⟩, True.intro⟩, step383983⟩, True.intro⟩, True.intro⟩, step383984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383985 : Forces 13 101 14 [1,4,11,0,12,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step421934 : Forces 13 101 15 [1,4,11,13,12,7,0,3,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421935 : Forces 13 101 15 [1,4,11,13,12,7,14,3,6,0,8,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step421936 : Forces 13 101 15 [1,4,11,13,12,7,0,3,6,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step383986 : Forces 13 101 14 [1,4,11,13,12,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step421934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421935⟩, True.intro⟩, True.intro⟩, step421936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383987 : Forces 13 101 14 [1,4,11,0,12,7,13,3,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383988 : Forces 13 101 14 [1,4,11,0,12,7,0,3,6,13,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step313327 : Forces 13 101 13 [1,4,11,0,12,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step383985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383986⟩, True.intro⟩, True.intro⟩, step383987⟩, True.intro⟩, True.intro⟩, step383988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313328 : Forces 13 101 13 [1,4,11,0,0,7,12,3,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313329 : Forces 13 101 13 [1,4,11,0,0,7,0,3,6,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step220114 : Forces 13 101 12 [1,4,11,0,0,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step313325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313326⟩, step313327⟩, True.intro⟩, step313328⟩, True.intro⟩, True.intro⟩, step313329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313330 : Forces 13 101 13 [1,4,0,11,0,7,0,3,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383989 : Forces 13 101 14 [1,4,12,11,0,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step421937 : Forces 13 101 15 [1,4,12,11,13,7,0,3,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421938 : Forces 13 101 15 [1,4,12,11,13,7,14,3,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step421939 : Forces 13 101 15 [1,4,12,11,13,7,0,3,6,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step383990 : Forces 13 101 14 [1,4,12,11,13,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step421937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421938⟩, True.intro⟩, True.intro⟩, step421939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383991 : Forces 13 101 14 [1,4,12,11,0,7,13,3,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383992 : Forces 13 101 14 [1,4,12,11,0,7,0,3,6,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step313331 : Forces 13 101 13 [1,4,12,11,0,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step383989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383990⟩, True.intro⟩, step383991⟩, True.intro⟩, True.intro⟩, step383992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383993 : Forces 13 101 14 [1,4,0,11,12,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step421940 : Forces 13 101 15 [1,4,13,11,12,7,0,3,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421941 : Forces 13 101 15 [1,4,13,11,12,7,14,3,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step421942 : Forces 13 101 15 [1,4,13,11,12,7,0,3,6,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step383994 : Forces 13 101 14 [1,4,13,11,12,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step421940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421941⟩, True.intro⟩, True.intro⟩, step421942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383995 : Forces 13 101 14 [1,4,0,11,12,7,13,3,6,0,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step383996 : Forces 13 101 14 [1,4,0,11,12,7,0,3,6,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step313332 : Forces 13 101 13 [1,4,0,11,12,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step383993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383995⟩, True.intro⟩, True.intro⟩, step383996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383997 : Forces 13 101 14 [1,4,0,11,0,7,12,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383998 : Forces 13 101 14 [1,4,13,11,0,7,12,3,6,0,8,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step383999 : Forces 13 101 14 [1,4,0,11,13,7,12,3,6,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step384000 : Forces 13 101 14 [1,4,0,11,0,7,12,3,6,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step313333 : Forces 13 101 13 [1,4,0,11,0,7,12,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step383997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383998⟩, True.intro⟩, step383999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313334 : Forces 13 101 13 [1,4,0,11,0,7,0,3,6,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step220115 : Forces 13 101 12 [1,4,0,11,0,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step313330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313331⟩, True.intro⟩, step313332⟩, True.intro⟩, step313333⟩, True.intro⟩, True.intro⟩, step313334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313335 : Forces 13 101 13 [1,4,0,0,11,7,0,3,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384001 : Forces 13 101 14 [1,4,12,0,11,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step421943 : Forces 13 101 15 [1,4,12,13,11,7,0,3,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421944 : Forces 13 101 15 [1,4,12,13,11,7,14,3,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421945 : Forces 13 101 15 [1,4,12,13,11,7,0,3,6,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step384002 : Forces 13 101 14 [1,4,12,13,11,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step421943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421944⟩, True.intro⟩, True.intro⟩, step421945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384003 : Forces 13 101 14 [1,4,12,0,11,7,13,3,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384004 : Forces 13 101 14 [1,4,12,0,11,7,0,3,6,13,8,2] [] Required := by
  refine priced 9 [(1,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step313336 : Forces 13 101 13 [1,4,12,0,11,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step384001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384002⟩, True.intro⟩, True.intro⟩, step384003⟩, True.intro⟩, True.intro⟩, step384004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384005 : Forces 13 101 14 [1,4,0,12,11,7,0,3,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384006 : Forces 13 101 14 [1,4,13,12,11,7,0,3,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step384007 : Forces 13 101 14 [1,4,0,12,11,7,13,3,6,0,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step384008 : Forces 13 101 14 [1,4,0,12,11,7,0,3,6,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step313337 : Forces 13 101 13 [1,4,0,12,11,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step384005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384007⟩, True.intro⟩, True.intro⟩, step384008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313338 : Forces 13 101 13 [1,4,0,0,11,7,12,3,6,0,8,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step313339 : Forces 13 101 13 [1,4,0,0,11,7,0,3,6,12,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step220116 : Forces 13 101 12 [1,4,0,0,11,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step313335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313336⟩, step313337⟩, True.intro⟩, True.intro⟩, step313338⟩, True.intro⟩, True.intro⟩, step313339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220117 : Forces 13 101 12 [1,4,0,0,0,7,11,3,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step220118 : Forces 13 101 12 [1,4,0,0,0,7,0,3,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step142114 : Forces 13 101 11 [1,4,0,0,0,7,0,3,6,0,8,2] [] Required := by
  refine splitGap ?_ step220113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220114⟩, step220115⟩, step220116⟩, True.intro⟩, step220117⟩, True.intro⟩, True.intro⟩, step220118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81430 : Forces 13 101 10 [1,4,0,0,0,7,0,3,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142114
  decide +kernel

theorem step38903 : Forces 13 101 9 [1,4,0,0,0,7,0,3,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step81430
  decide +kernel

theorem step17446 : Forces 13 101 8 [1,4,0,0,0,7,0,3,6,0,0,2] [] Required := by
  refine splitGap ?_ step38897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38898⟩, step38899⟩, step38900⟩, True.intro⟩, step38901⟩, True.intro⟩, True.intro⟩, step38902⟩, step38903⟩, True.intro⟩
  decide +kernel

theorem step17447 : Forces 13 101 8 [1,4,0,0,0,0,7,3,6,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

theorem step17448 : Forces 13 101 8 [1,4,0,0,0,0,0,3,6,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a462d055544d34518828c2)] ?_
  decide +kernel

theorem step17449 : Forces 13 101 8 [1,4,0,0,0,0,0,3,6,0,7,2] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step8093 : Forces 13 101 7 [1,4,0,0,0,0,0,3,6,0,0,2] [] Required := by
  refine splitGap ?_ step17442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17443⟩, step17444⟩, step17445⟩, step17446⟩, step17447⟩, True.intro⟩, True.intro⟩, step17448⟩, step17449⟩, True.intro⟩
  decide +kernel

theorem step17450 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
