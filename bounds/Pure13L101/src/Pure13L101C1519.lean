import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41634 : Forces 13 101 9 [1,5,0,0,0,0,7,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step86078 : Forces 13 101 10 [1,5,8,0,0,0,7,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step86079 : Forces 13 101 10 [1,5,8,9,0,0,7,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147349 : Forces 13 101 11 [1,5,8,0,9,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147350 : Forces 13 101 11 [1,5,8,10,9,0,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(476,p 0x19316a2a5250252722318a),(476,p 0xc98b5094a4398c),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step147351 : Forces 13 101 11 [1,5,8,0,9,10,7,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147352 : Forces 13 101 11 [1,5,8,0,9,0,7,4,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147353 : Forces 13 101 11 [1,5,8,0,9,0,7,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step86080 : Forces 13 101 10 [1,5,8,0,9,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147350⟩, True.intro⟩, step147351⟩, True.intro⟩, True.intro⟩, step147352⟩, True.intro⟩, step147353⟩, True.intro⟩
  decide +kernel

theorem step86081 : Forces 13 101 10 [1,5,8,0,0,9,7,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step86082 : Forces 13 101 10 [1,5,8,0,0,0,7,4,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86083 : Forces 13 101 10 [1,5,8,0,0,0,7,4,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41635 : Forces 13 101 9 [1,5,8,0,0,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86079⟩, step86080⟩, step86081⟩, True.intro⟩, True.intro⟩, step86082⟩, True.intro⟩, step86083⟩, True.intro⟩
  decide +kernel

theorem step86084 : Forces 13 101 10 [1,5,0,8,0,0,7,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step86085 : Forces 13 101 10 [1,5,9,8,0,0,7,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147354 : Forces 13 101 11 [1,5,0,8,9,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147355 : Forces 13 101 11 [1,5,10,8,9,0,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(476,p 0x19316a2a5250252722318a),(476,p 0xc98b5094a4398c),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step147356 : Forces 13 101 11 [1,5,0,8,9,10,7,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147357 : Forces 13 101 11 [1,5,0,8,9,0,7,4,10,3,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step424341 : Forces 13 101 15 [1,5,0,8,9,0,7,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424342 : Forces 13 101 15 [1,5,14,8,9,0,7,4,0,3,10,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step448288 : Forces 13 101 17 [1,5,0,8,9,14,7,4,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448289 : Forces 13 101 17 [1,5,16,8,9,14,7,4,0,3,10,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step448290 : Forces 13 101 17 [1,5,0,8,9,14,7,4,16,3,10,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step441371 : Forces 13 101 16 [1,5,0,8,9,14,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step448288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424343 : Forces 13 101 15 [1,5,0,8,9,14,7,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441371
  decide +kernel

theorem step424344 : Forces 13 101 15 [1,5,0,8,9,0,7,4,14,3,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387536 : Forces 13 101 14 [1,5,0,8,9,0,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424342⟩, True.intro⟩, True.intro⟩, step424343⟩, True.intro⟩, True.intro⟩, step424344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318561 : Forces 13 101 13 [1,5,0,8,9,0,7,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387536
  decide +kernel

theorem step225383 : Forces 13 101 12 [1,5,0,8,9,0,7,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318561
  decide +kernel

theorem step147358 : Forces 13 101 11 [1,5,0,8,9,0,7,4,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225383
  decide +kernel

theorem step86086 : Forces 13 101 10 [1,5,0,8,9,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147355⟩, True.intro⟩, True.intro⟩, step147356⟩, True.intro⟩, True.intro⟩, step147357⟩, True.intro⟩, step147358⟩, True.intro⟩
  decide +kernel

theorem step147359 : Forces 13 101 11 [1,5,0,8,0,9,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147360 : Forces 13 101 11 [1,5,10,8,0,9,7,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step147361 : Forces 13 101 11 [1,5,0,8,10,9,7,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147362 : Forces 13 101 11 [1,5,0,8,0,9,7,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step424345 : Forces 13 101 15 [1,5,0,8,0,9,7,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424346 : Forces 13 101 15 [1,5,14,8,0,9,7,4,0,3,10,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step450287 : Forces 13 101 18 [1,5,0,8,14,9,7,4,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450288 : Forces 13 101 18 [1,5,17,8,14,9,7,4,0,3,10,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step450289 : Forces 13 101 18 [1,5,0,8,14,9,7,4,17,3,10,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step448291 : Forces 13 101 17 [1,5,0,8,14,9,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step450287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441372 : Forces 13 101 16 [1,5,0,8,14,9,7,4,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step448291
  decide +kernel

theorem step424347 : Forces 13 101 15 [1,5,0,8,14,9,7,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441372
  decide +kernel

theorem step424348 : Forces 13 101 15 [1,5,0,8,0,9,7,4,14,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step387537 : Forces 13 101 14 [1,5,0,8,0,9,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424346⟩, True.intro⟩, step424347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318562 : Forces 13 101 13 [1,5,0,8,0,9,7,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387537
  decide +kernel

theorem step225384 : Forces 13 101 12 [1,5,0,8,0,9,7,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318562
  decide +kernel

theorem step147363 : Forces 13 101 11 [1,5,0,8,0,9,7,4,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225384
  decide +kernel

theorem step86087 : Forces 13 101 10 [1,5,0,8,0,9,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147360⟩, True.intro⟩, step147361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147362⟩, True.intro⟩, step147363⟩, True.intro⟩
  decide +kernel

theorem step86088 : Forces 13 101 10 [1,5,0,8,0,0,7,4,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step86089 : Forces 13 101 10 [1,5,0,8,0,0,7,4,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41636 : Forces 13 101 9 [1,5,0,8,0,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86085⟩, True.intro⟩, step86086⟩, step86087⟩, True.intro⟩, True.intro⟩, step86088⟩, True.intro⟩, step86089⟩, True.intro⟩
  decide +kernel

theorem step86090 : Forces 13 101 10 [1,5,0,0,8,0,7,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147364 : Forces 13 101 11 [1,5,9,0,8,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147365 : Forces 13 101 11 [1,5,9,10,8,0,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(476,p 0x19316a2a5250252722318a),(476,p 0xc98b5094a4398c),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step147366 : Forces 13 101 11 [1,5,9,0,8,10,7,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147367 : Forces 13 101 11 [1,5,9,0,8,0,7,4,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step147368 : Forces 13 101 11 [1,5,9,0,8,0,7,4,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step86091 : Forces 13 101 10 [1,5,9,0,8,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147365⟩, True.intro⟩, step147366⟩, True.intro⟩, True.intro⟩, step147367⟩, True.intro⟩, step147368⟩, True.intro⟩
  decide +kernel

theorem step147369 : Forces 13 101 11 [1,5,0,9,8,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147370 : Forces 13 101 11 [1,5,10,9,8,0,7,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(476,p 0x19316a2a5250252722318a),(476,p 0xc98b5094a4398c),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step147371 : Forces 13 101 11 [1,5,0,9,8,10,7,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147372 : Forces 13 101 11 [1,5,0,9,8,0,7,4,10,3,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step424349 : Forces 13 101 15 [1,5,0,9,8,0,7,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424350 : Forces 13 101 15 [1,5,14,9,8,0,7,4,0,3,10,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step448292 : Forces 13 101 17 [1,5,0,9,8,14,7,4,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448293 : Forces 13 101 17 [1,5,16,9,8,14,7,4,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448294 : Forces 13 101 17 [1,5,0,9,8,14,7,4,16,3,10,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step441373 : Forces 13 101 16 [1,5,0,9,8,14,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step448292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424351 : Forces 13 101 15 [1,5,0,9,8,14,7,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441373
  decide +kernel

theorem step424352 : Forces 13 101 15 [1,5,0,9,8,0,7,4,14,3,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387538 : Forces 13 101 14 [1,5,0,9,8,0,7,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424350⟩, True.intro⟩, True.intro⟩, step424351⟩, True.intro⟩, True.intro⟩, step424352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318563 : Forces 13 101 13 [1,5,0,9,8,0,7,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387538
  decide +kernel

theorem step225385 : Forces 13 101 12 [1,5,0,9,8,0,7,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318563
  decide +kernel

theorem step147373 : Forces 13 101 11 [1,5,0,9,8,0,7,4,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225385
  decide +kernel

theorem step86092 : Forces 13 101 10 [1,5,0,9,8,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147370⟩, True.intro⟩, True.intro⟩, step147371⟩, True.intro⟩, True.intro⟩, step147372⟩, True.intro⟩, step147373⟩, True.intro⟩
  decide +kernel

theorem step147374 : Forces 13 101 11 [1,5,0,0,8,9,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step147375 : Forces 13 101 11 [1,5,10,0,8,9,7,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step147376 : Forces 13 101 11 [1,5,0,10,8,9,7,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x19316a2a525024418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step147377 : Forces 13 101 11 [1,5,0,0,8,9,7,4,10,3,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step147378 : Forces 13 101 11 [1,5,0,0,8,9,7,4,0,3,10,2] [] Required := by
  refine priced 10000 [(1667,p 0xa94940d1c318818c2),(1666,p 0x992940b1c318818c2),(1667,p 0x2108)] ?_
  decide +kernel

theorem step86093 : Forces 13 101 10 [1,5,0,0,8,9,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147375⟩, step147376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147377⟩, True.intro⟩, step147378⟩, True.intro⟩
  decide +kernel

theorem step86094 : Forces 13 101 10 [1,5,0,0,8,0,7,4,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step86095 : Forces 13 101 10 [1,5,0,0,8,0,7,4,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41637 : Forces 13 101 9 [1,5,0,0,8,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86091⟩, step86092⟩, True.intro⟩, step86093⟩, True.intro⟩, True.intro⟩, step86094⟩, True.intro⟩, step86095⟩, True.intro⟩
  decide +kernel

theorem step86096 : Forces 13 101 10 [1,5,0,0,0,8,7,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step86097 : Forces 13 101 10 [1,5,9,0,0,8,7,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147379 : Forces 13 101 11 [1,5,0,9,0,8,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147380 : Forces 13 101 11 [1,5,10,9,0,8,7,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step147381 : Forces 13 101 11 [1,5,0,9,10,8,7,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step147382 : Forces 13 101 11 [1,5,0,9,0,8,7,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step147383 : Forces 13 101 11 [1,5,0,9,0,8,7,4,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86098 : Forces 13 101 10 [1,5,0,9,0,8,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147380⟩, True.intro⟩, step147381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147382⟩, True.intro⟩, step147383⟩, True.intro⟩
  decide +kernel

theorem step86099 : Forces 13 101 10 [1,5,0,0,9,8,7,4,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step86100 : Forces 13 101 10 [1,5,0,0,0,8,7,4,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step86101 : Forces 13 101 10 [1,5,0,0,0,8,7,4,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41638 : Forces 13 101 9 [1,5,0,0,0,8,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86097⟩, step86098⟩, step86099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86100⟩, True.intro⟩, step86101⟩, True.intro⟩
  decide +kernel

theorem step41639 : Forces 13 101 9 [1,5,0,0,0,0,7,4,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41640 : Forces 13 101 9 [1,5,0,0,0,0,7,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18882 : Forces 13 101 8 [1,5,0,0,0,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41635⟩, step41636⟩, step41637⟩, step41638⟩, True.intro⟩, True.intro⟩, step41639⟩, True.intro⟩, step41640⟩, True.intro⟩
  decide +kernel

theorem step18883 : Forces 13 101 8 [1,5,0,0,0,0,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step41641 : Forces 13 101 9 [1,5,0,0,0,0,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step41642 : Forces 13 101 9 [1,5,8,0,0,0,0,4,0,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x25291e6962108)] ?_
  decide +kernel

theorem step41643 : Forces 13 101 9 [1,5,0,8,0,0,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282689e31482c418820c2),(556,p 0x1134529418c6),(1666,p 0xf34529418c6),(556,p 0x79a294a),(555,p 0x1a294a)] ?_
  decide +kernel

theorem step225386 : Forces 13 101 12 [1,5,0,0,8,0,0,4,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step225387 : Forces 13 101 12 [1,5,11,0,8,0,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(2500,p 0x2a4a5044d18c5162106),(833,p 0xa9294113463142108),(1667,p 0x4463182108)] ?_
  decide +kernel

theorem step225388 : Forces 13 101 12 [1,5,0,11,8,0,0,4,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98941544831431882c518828c2),(1,p 0x3c631818c6),(1,p 0x1e318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step387539 : Forces 13 101 14 [1,5,0,0,8,11,0,4,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387540 : Forces 13 101 14 [1,5,13,0,8,11,0,4,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step424353 : Forces 13 101 15 [1,5,0,13,8,11,0,4,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424354 : Forces 13 101 15 [1,5,14,13,8,11,0,4,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step441374 : Forces 13 101 16 [1,5,0,13,8,11,14,4,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441375 : Forces 13 101 16 [1,5,15,13,8,11,14,4,0,3,7,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step441376 : Forces 13 101 16 [1,5,0,13,8,11,14,4,15,3,7,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step424355 : Forces 13 101 15 [1,5,0,13,8,11,14,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step441374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424356 : Forces 13 101 15 [1,5,0,13,8,11,0,4,14,3,7,2] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step387541 : Forces 13 101 14 [1,5,0,13,8,11,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step424353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424355⟩, True.intro⟩, step424356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424357 : Forces 13 101 15 [1,5,0,0,8,11,13,4,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step424358 : Forces 13 101 15 [1,5,14,0,8,11,13,4,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step441377 : Forces 13 101 16 [1,5,0,14,8,11,13,4,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448295 : Forces 13 101 17 [1,5,15,14,8,11,13,4,0,3,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448296 : Forces 13 101 17 [1,5,15,14,8,11,13,4,16,3,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step441378 : Forces 13 101 16 [1,5,15,14,8,11,13,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step448295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441379 : Forces 13 101 16 [1,5,0,14,8,11,13,4,15,3,7,2] [] Required := by
  refine collision 3 5 7 10 22 ?_
  decide +kernel

theorem step424359 : Forces 13 101 15 [1,5,0,14,8,11,13,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step441377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424360 : Forces 13 101 15 [1,5,0,0,8,11,13,4,14,3,7,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step387542 : Forces 13 101 14 [1,5,0,0,8,11,13,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step424357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424358⟩, step424359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387543 : Forces 13 101 14 [1,5,0,0,8,11,0,4,13,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step318564 : Forces 13 101 13 [1,5,0,0,8,11,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step387539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387540⟩, step387541⟩, True.intro⟩, True.intro⟩, step387542⟩, True.intro⟩, step387543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225389 : Forces 13 101 12 [1,5,0,0,8,11,0,4,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318564
  decide +kernel

theorem step225390 : Forces 13 101 12 [1,5,0,0,8,0,11,4,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c890628d2c418820c2),(3,p 0x18c61218c6)] ?_
  decide +kernel

theorem step225391 : Forces 13 101 12 [1,5,0,0,8,0,0,4,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step147384 : Forces 13 101 11 [1,5,0,0,8,0,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step225386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225387⟩, step225388⟩, True.intro⟩, step225389⟩, step225390⟩, True.intro⟩, step225391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86102 : Forces 13 101 10 [1,5,0,0,8,0,0,4,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147384
  decide +kernel

theorem step41644 : Forces 13 101 9 [1,5,0,0,8,0,0,4,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step86102
  decide +kernel

theorem step225392 : Forces 13 101 12 [1,5,0,0,0,8,0,4,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step225393 : Forces 13 101 12 [1,5,11,0,0,8,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(769,p 0xc98941120e61a68841842082102),(769,p 0xa9294111ce61a2108),(770,p 0x52521ce71a2108),(3846,p 0x1ce7162108)] ?_
  decide +kernel

theorem step225394 : Forces 13 101 12 [1,5,0,11,0,8,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61e314824418820c2),(3333,p 0xe738529418c6),(1112,p 0x294a)] ?_
  decide +kernel

theorem step387544 : Forces 13 101 14 [1,5,0,0,11,8,0,4,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387545 : Forces 13 101 14 [1,5,13,0,11,8,0,4,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step424361 : Forces 13 101 15 [1,5,0,13,11,8,0,4,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424362 : Forces 13 101 15 [1,5,14,13,11,8,0,4,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step441380 : Forces 13 101 16 [1,5,0,13,11,8,14,4,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441381 : Forces 13 101 16 [1,5,15,13,11,8,14,4,0,3,7,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step441382 : Forces 13 101 16 [1,5,0,13,11,8,14,4,15,3,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step424363 : Forces 13 101 15 [1,5,0,13,11,8,14,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step441380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424364 : Forces 13 101 15 [1,5,0,13,11,8,0,4,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387546 : Forces 13 101 14 [1,5,0,13,11,8,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step424361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424363⟩, True.intro⟩, step424364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387547 : Forces 13 101 14 [1,5,0,0,11,8,13,4,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step387548 : Forces 13 101 14 [1,5,0,0,11,8,0,4,13,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step318565 : Forces 13 101 13 [1,5,0,0,11,8,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step387544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387545⟩, step387546⟩, True.intro⟩, True.intro⟩, step387547⟩, True.intro⟩, step387548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225395 : Forces 13 101 12 [1,5,0,0,11,8,0,4,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318565
  decide +kernel

theorem step225396 : Forces 13 101 12 [1,5,0,0,0,8,11,4,0,3,7,2] [] Required := by
  refine priced 5 [(1,p 0x2e525034b24318818c2),(1,p 0x59218c6),(1,p 0x162108)] ?_
  decide +kernel

theorem step225397 : Forces 13 101 12 [1,5,0,0,0,8,0,4,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step147385 : Forces 13 101 11 [1,5,0,0,0,8,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step225392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225393⟩, step225394⟩, step225395⟩, True.intro⟩, step225396⟩, True.intro⟩, step225397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86103 : Forces 13 101 10 [1,5,0,0,0,8,0,4,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147385
  decide +kernel

theorem step41645 : Forces 13 101 9 [1,5,0,0,0,8,0,4,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step86103
  decide +kernel

theorem step41646 : Forces 13 101 9 [1,5,0,0,0,0,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41647 : Forces 13 101 9 [1,5,0,0,0,0,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18884 : Forces 13 101 8 [1,5,0,0,0,0,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41642⟩, step41643⟩, step41644⟩, step41645⟩, step41646⟩, True.intro⟩, step41647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
