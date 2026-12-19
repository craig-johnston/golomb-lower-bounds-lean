import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39585 : Forces 13 101 9 [1,5,0,0,0,0,7,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step82560 : Forces 13 101 10 [1,5,8,0,0,0,7,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step82561 : Forces 13 101 10 [1,5,8,9,0,0,7,3,0,4,0,2] [] Required := by
  refine priced 10002 [(179,p 0x3262d454a4a0524e45118a40a51852882942),(1428,p 0xc98b51529281293913452902946),(893,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step221293 : Forces 13 101 12 [1,5,8,0,9,0,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221294 : Forces 13 101 12 [1,5,8,11,9,0,7,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0x3262d464c4a0524e4c83143188),(953,p 0x19316a2a5250252722398a),(1190,p 0xc5ac318c)] ?_
  decide +kernel

theorem step221295 : Forces 13 101 12 [1,5,8,0,9,11,7,3,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step221296 : Forces 13 101 12 [1,5,8,0,9,0,7,3,11,4,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step221297 : Forces 13 101 12 [1,5,8,0,9,0,7,3,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step143366 : Forces 13 101 11 [1,5,8,0,9,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221294⟩, True.intro⟩, step221295⟩, True.intro⟩, True.intro⟩, step221296⟩, True.intro⟩, step221297⟩, True.intro⟩
  decide +kernel

theorem step82562 : Forces 13 101 10 [1,5,8,0,9,0,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143366
  decide +kernel

theorem step82563 : Forces 13 101 10 [1,5,8,0,0,9,7,3,0,4,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step82564 : Forces 13 101 10 [1,5,8,0,0,0,7,3,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step82565 : Forces 13 101 10 [1,5,8,0,0,0,7,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step39586 : Forces 13 101 9 [1,5,8,0,0,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82561⟩, step82562⟩, step82563⟩, True.intro⟩, True.intro⟩, step82564⟩, True.intro⟩, step82565⟩, True.intro⟩
  decide +kernel

theorem step82566 : Forces 13 101 10 [1,5,0,8,0,0,7,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step82567 : Forces 13 101 10 [1,5,9,8,0,0,7,3,0,4,0,2] [] Required := by
  refine priced 10002 [(179,p 0x3262d454a4a0524e45118a40a51852882942),(1428,p 0xc98b51529281293913452902946),(893,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step221298 : Forces 13 101 12 [1,5,0,8,9,0,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221299 : Forces 13 101 12 [1,5,11,8,9,0,7,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step221300 : Forces 13 101 12 [1,5,0,8,9,11,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step221301 : Forces 13 101 12 [1,5,0,8,9,0,7,3,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step221302 : Forces 13 101 12 [1,5,0,8,9,0,7,3,0,4,11,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step143367 : Forces 13 101 11 [1,5,0,8,9,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221299⟩, True.intro⟩, True.intro⟩, step221300⟩, True.intro⟩, True.intro⟩, step221301⟩, True.intro⟩, step221302⟩, True.intro⟩
  decide +kernel

theorem step82568 : Forces 13 101 10 [1,5,0,8,9,0,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143367
  decide +kernel

theorem step221303 : Forces 13 101 12 [1,5,0,8,0,9,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step221304 : Forces 13 101 12 [1,5,11,8,0,9,7,3,0,4,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step221305 : Forces 13 101 12 [1,5,0,8,11,9,7,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step221306 : Forces 13 101 12 [1,5,0,8,0,9,7,3,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step314567 : Forces 13 101 13 [1,5,0,8,0,9,7,3,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314568 : Forces 13 101 13 [1,5,12,8,0,9,7,3,0,4,11,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422543 : Forces 13 101 15 [1,5,0,8,12,9,7,3,0,4,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422544 : Forces 13 101 15 [1,5,14,8,12,9,7,3,0,4,11,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step422545 : Forces 13 101 15 [1,5,0,8,12,9,7,3,14,4,11,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385001 : Forces 13 101 14 [1,5,0,8,12,9,7,3,0,4,11,2] [] Required := by
  refine splitGap ?_ step422543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314569 : Forces 13 101 13 [1,5,0,8,12,9,7,3,0,4,11,2] [] Required := by
  refine advance 10 12 ?_ step385001
  decide +kernel

theorem step314570 : Forces 13 101 13 [1,5,0,8,0,9,7,3,12,4,11,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221307 : Forces 13 101 12 [1,5,0,8,0,9,7,3,0,4,11,2] [] Required := by
  refine splitGap ?_ step314567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314568⟩, True.intro⟩, step314569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143368 : Forces 13 101 11 [1,5,0,8,0,9,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221304⟩, True.intro⟩, step221305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221306⟩, True.intro⟩, step221307⟩, True.intro⟩
  decide +kernel

theorem step82569 : Forces 13 101 10 [1,5,0,8,0,9,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143368
  decide +kernel

theorem step82570 : Forces 13 101 10 [1,5,0,8,0,0,7,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step314571 : Forces 13 101 13 [1,5,0,8,0,0,7,3,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314572 : Forces 13 101 13 [1,5,12,8,0,0,7,3,0,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089a2948)] ?_
  decide +kernel

theorem step422546 : Forces 13 101 15 [1,5,0,8,12,0,7,3,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step422547 : Forces 13 101 15 [1,5,14,8,12,0,7,3,0,4,9,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step422548 : Forces 13 101 15 [1,5,0,8,12,14,7,3,0,4,9,2] [] Required := by
  refine priced 4999 [(357,p 0xc98940c49c524c2c518828c2),(1786,p 0x18c6)] ?_
  decide +kernel

theorem step422549 : Forces 13 101 15 [1,5,0,8,12,0,7,3,14,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step385002 : Forces 13 101 14 [1,5,0,8,12,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step422546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422547⟩, True.intro⟩, True.intro⟩, step422548⟩, True.intro⟩, True.intro⟩, step422549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314573 : Forces 13 101 13 [1,5,0,8,12,0,7,3,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step385002
  decide +kernel

theorem step422550 : Forces 13 101 15 [1,5,0,8,0,12,7,3,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422551 : Forces 13 101 15 [1,5,14,8,0,12,7,3,0,4,9,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step422552 : Forces 13 101 15 [1,5,0,8,14,12,7,3,0,4,9,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step422553 : Forces 13 101 15 [1,5,0,8,0,12,7,3,14,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step385003 : Forces 13 101 14 [1,5,0,8,0,12,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step422550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422551⟩, True.intro⟩, step422552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314574 : Forces 13 101 13 [1,5,0,8,0,12,7,3,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step385003
  decide +kernel

theorem step314575 : Forces 13 101 13 [1,5,0,8,0,0,7,3,12,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221308 : Forces 13 101 12 [1,5,0,8,0,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step314571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314572⟩, True.intro⟩, step314573⟩, step314574⟩, True.intro⟩, True.intro⟩, step314575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143369 : Forces 13 101 11 [1,5,0,8,0,0,7,3,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step221308
  decide +kernel

theorem step82571 : Forces 13 101 10 [1,5,0,8,0,0,7,3,0,4,9,2] [] Required := by
  refine advance 6 8 ?_ step143369
  decide +kernel

theorem step39587 : Forces 13 101 9 [1,5,0,8,0,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82567⟩, True.intro⟩, step82568⟩, step82569⟩, True.intro⟩, True.intro⟩, step82570⟩, True.intro⟩, step82571⟩, True.intro⟩
  decide +kernel

theorem step82572 : Forces 13 101 10 [1,5,0,0,8,0,7,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step221309 : Forces 13 101 12 [1,5,9,0,8,0,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221310 : Forces 13 101 12 [1,5,9,11,8,0,7,3,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221311 : Forces 13 101 12 [1,5,9,0,8,11,7,3,0,4,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c58841842082102),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step221312 : Forces 13 101 12 [1,5,9,0,8,0,7,3,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step221313 : Forces 13 101 12 [1,5,9,0,8,0,7,3,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step143370 : Forces 13 101 11 [1,5,9,0,8,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221310⟩, True.intro⟩, step221311⟩, True.intro⟩, True.intro⟩, step221312⟩, True.intro⟩, step221313⟩, True.intro⟩
  decide +kernel

theorem step82573 : Forces 13 101 10 [1,5,9,0,8,0,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143370
  decide +kernel

theorem step221314 : Forces 13 101 12 [1,5,0,9,8,0,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221315 : Forces 13 101 12 [1,5,11,9,8,0,7,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step221316 : Forces 13 101 12 [1,5,0,9,8,11,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step221317 : Forces 13 101 12 [1,5,0,9,8,0,7,3,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step221318 : Forces 13 101 12 [1,5,0,9,8,0,7,3,0,4,11,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step143371 : Forces 13 101 11 [1,5,0,9,8,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221315⟩, True.intro⟩, True.intro⟩, step221316⟩, True.intro⟩, True.intro⟩, step221317⟩, True.intro⟩, step221318⟩, True.intro⟩
  decide +kernel

theorem step82574 : Forces 13 101 10 [1,5,0,9,8,0,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143371
  decide +kernel

theorem step82575 : Forces 13 101 10 [1,5,0,0,8,9,7,3,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step82576 : Forces 13 101 10 [1,5,0,0,8,0,7,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step314576 : Forces 13 101 13 [1,5,0,0,8,0,7,3,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step422554 : Forces 13 101 15 [1,5,12,0,8,0,7,3,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447767 : Forces 13 101 17 [1,5,12,14,8,0,7,3,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447768 : Forces 13 101 17 [1,5,12,14,8,16,7,3,0,4,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step447769 : Forces 13 101 17 [1,5,12,14,8,0,7,3,16,4,9,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step440398 : Forces 13 101 16 [1,5,12,14,8,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step447767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447768⟩, True.intro⟩, True.intro⟩, step447769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422555 : Forces 13 101 15 [1,5,12,14,8,0,7,3,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step440398
  decide +kernel

theorem step447770 : Forces 13 101 17 [1,5,12,0,8,14,7,3,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447771 : Forces 13 101 17 [1,5,12,16,8,14,7,3,0,4,9,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step447772 : Forces 13 101 17 [1,5,12,0,8,14,7,3,16,4,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step440399 : Forces 13 101 16 [1,5,12,0,8,14,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step447770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422556 : Forces 13 101 15 [1,5,12,0,8,14,7,3,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step440399
  decide +kernel

theorem step422557 : Forces 13 101 15 [1,5,12,0,8,0,7,3,14,4,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step385004 : Forces 13 101 14 [1,5,12,0,8,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step422554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422555⟩, True.intro⟩, step422556⟩, True.intro⟩, True.intro⟩, step422557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314577 : Forces 13 101 13 [1,5,12,0,8,0,7,3,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step385004
  decide +kernel

theorem step422558 : Forces 13 101 15 [1,5,0,12,8,0,7,3,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step422559 : Forces 13 101 15 [1,5,14,12,8,0,7,3,0,4,9,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step422560 : Forces 13 101 15 [1,5,0,12,8,14,7,3,0,4,9,2] [] Required := by
  refine priced 4999 [(357,p 0xc98940c49c524c2c518828c2),(1786,p 0x18c6)] ?_
  decide +kernel

theorem step422561 : Forces 13 101 15 [1,5,0,12,8,0,7,3,14,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step385005 : Forces 13 101 14 [1,5,0,12,8,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step422558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422559⟩, True.intro⟩, True.intro⟩, step422560⟩, True.intro⟩, True.intro⟩, step422561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314578 : Forces 13 101 13 [1,5,0,12,8,0,7,3,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step385005
  decide +kernel

theorem step422562 : Forces 13 101 15 [1,5,0,0,8,12,7,3,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step422563 : Forces 13 101 15 [1,5,14,0,8,12,7,3,0,4,9,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step422564 : Forces 13 101 15 [1,5,0,14,8,12,7,3,0,4,9,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step422565 : Forces 13 101 15 [1,5,0,0,8,12,7,3,14,4,9,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step385006 : Forces 13 101 14 [1,5,0,0,8,12,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step422562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422563⟩, step422564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314579 : Forces 13 101 13 [1,5,0,0,8,12,7,3,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step385006
  decide +kernel

theorem step314580 : Forces 13 101 13 [1,5,0,0,8,0,7,3,12,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221319 : Forces 13 101 12 [1,5,0,0,8,0,7,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step314576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314577⟩, step314578⟩, True.intro⟩, step314579⟩, True.intro⟩, True.intro⟩, step314580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143372 : Forces 13 101 11 [1,5,0,0,8,0,7,3,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step221319
  decide +kernel

theorem step82577 : Forces 13 101 10 [1,5,0,0,8,0,7,3,0,4,9,2] [] Required := by
  refine advance 6 8 ?_ step143372
  decide +kernel

theorem step39588 : Forces 13 101 9 [1,5,0,0,8,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82573⟩, step82574⟩, True.intro⟩, step82575⟩, True.intro⟩, True.intro⟩, step82576⟩, True.intro⟩, step82577⟩, True.intro⟩
  decide +kernel

theorem step82578 : Forces 13 101 10 [1,5,0,0,0,8,7,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step82579 : Forces 13 101 10 [1,5,9,0,0,8,7,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step221320 : Forces 13 101 12 [1,5,0,9,0,8,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step221321 : Forces 13 101 12 [1,5,11,9,0,8,7,3,0,4,0,2] [] Required := by
  refine priced 10003 [(132,p 0x19316a2a5250292712931120a40a51852882942),(1447,p 0x19316a2a525025271e2948),(921,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step221322 : Forces 13 101 12 [1,5,0,9,11,8,7,3,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x64c5a8c98940a49c524c34518828c2),(909,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step221323 : Forces 13 101 12 [1,5,0,9,0,8,7,3,11,4,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step221324 : Forces 13 101 12 [1,5,0,9,0,8,7,3,0,4,11,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143373 : Forces 13 101 11 [1,5,0,9,0,8,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221321⟩, True.intro⟩, step221322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221323⟩, True.intro⟩, step221324⟩, True.intro⟩
  decide +kernel

theorem step82580 : Forces 13 101 10 [1,5,0,9,0,8,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143373
  decide +kernel

theorem step82581 : Forces 13 101 10 [1,5,0,0,9,8,7,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82582 : Forces 13 101 10 [1,5,0,0,0,8,7,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step82583 : Forces 13 101 10 [1,5,0,0,0,8,7,3,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step39589 : Forces 13 101 9 [1,5,0,0,0,8,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82579⟩, step82580⟩, step82581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82582⟩, True.intro⟩, step82583⟩, True.intro⟩
  decide +kernel

theorem step39590 : Forces 13 101 9 [1,5,0,0,0,0,7,3,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step39591 : Forces 13 101 9 [1,5,0,0,0,0,7,3,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17821 : Forces 13 101 8 [1,5,0,0,0,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39586⟩, step39587⟩, step39588⟩, step39589⟩, True.intro⟩, True.intro⟩, step39590⟩, True.intro⟩, step39591⟩, True.intro⟩
  decide +kernel

theorem step17822 : Forces 13 101 8 [1,5,0,0,0,0,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step39592 : Forces 13 101 9 [1,5,0,0,0,0,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step39593 : Forces 13 101 9 [1,5,8,0,0,0,0,3,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step143374 : Forces 13 101 11 [1,5,0,8,0,0,0,3,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step143375 : Forces 13 101 11 [1,5,10,8,0,0,0,3,0,4,7,2] [] Required := by
  refine priced 9999 [(294,p 0xc98941544d18a40a51852882942),(294,p 0x1931282289a2948),(2353,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step314581 : Forces 13 101 13 [1,5,0,8,10,0,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step314582 : Forces 13 101 13 [1,5,12,8,10,0,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422566 : Forces 13 101 15 [1,5,0,8,10,12,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422567 : Forces 13 101 15 [1,5,14,8,10,12,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step440400 : Forces 13 101 16 [1,5,0,8,10,12,14,3,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440401 : Forces 13 101 16 [1,5,15,8,10,12,14,3,0,4,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step440402 : Forces 13 101 16 [1,5,0,8,10,12,14,3,15,4,7,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step422568 : Forces 13 101 15 [1,5,0,8,10,12,14,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step440400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422569 : Forces 13 101 15 [1,5,0,8,10,12,0,3,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step385007 : Forces 13 101 14 [1,5,0,8,10,12,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422568⟩, True.intro⟩, step422569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314583 : Forces 13 101 13 [1,5,0,8,10,12,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385007
  decide +kernel

theorem step422570 : Forces 13 101 15 [1,5,0,8,10,0,12,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step422571 : Forces 13 101 15 [1,5,14,8,10,0,12,3,0,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143188)] ?_
  decide +kernel

theorem step447773 : Forces 13 101 17 [1,5,0,8,10,14,12,3,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447774 : Forces 13 101 17 [1,5,16,8,10,14,12,3,0,4,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step447775 : Forces 13 101 17 [1,5,0,8,10,14,12,3,16,4,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step440403 : Forces 13 101 16 [1,5,0,8,10,14,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step447773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422572 : Forces 13 101 15 [1,5,0,8,10,14,12,3,0,4,7,2] [] Required := by
  refine advance 6 8 ?_ step440403
  decide +kernel

theorem step422573 : Forces 13 101 15 [1,5,0,8,10,0,12,3,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step385008 : Forces 13 101 14 [1,5,0,8,10,0,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422571⟩, True.intro⟩, True.intro⟩, step422572⟩, True.intro⟩, True.intro⟩, step422573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314584 : Forces 13 101 13 [1,5,0,8,10,0,12,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385008
  decide +kernel

theorem step314585 : Forces 13 101 13 [1,5,0,8,10,0,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step221325 : Forces 13 101 12 [1,5,0,8,10,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314582⟩, True.intro⟩, True.intro⟩, step314583⟩, step314584⟩, True.intro⟩, step314585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143376 : Forces 13 101 11 [1,5,0,8,10,0,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221325
  decide +kernel

theorem step314586 : Forces 13 101 13 [1,5,0,8,0,10,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314587 : Forces 13 101 13 [1,5,12,8,0,10,0,3,0,4,7,2] [] Required := by
  refine priced 5 [(1,p 0xb94941120e61a2948),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step422574 : Forces 13 101 15 [1,5,0,8,12,10,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422575 : Forces 13 101 15 [1,5,14,8,12,10,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step440404 : Forces 13 101 16 [1,5,0,8,12,10,14,3,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440405 : Forces 13 101 16 [1,5,15,8,12,10,14,3,0,4,7,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step440406 : Forces 13 101 16 [1,5,0,8,12,10,14,3,15,4,7,2] [] Required := by
  refine collision 4 6 7 10 22 ?_
  decide +kernel

theorem step422576 : Forces 13 101 15 [1,5,0,8,12,10,14,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step440404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422577 : Forces 13 101 15 [1,5,0,8,12,10,0,3,14,4,7,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step385009 : Forces 13 101 14 [1,5,0,8,12,10,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422576⟩, True.intro⟩, step422577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314588 : Forces 13 101 13 [1,5,0,8,12,10,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385009
  decide +kernel

theorem step422578 : Forces 13 101 15 [1,5,0,8,0,10,12,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422579 : Forces 13 101 15 [1,5,14,8,0,10,12,3,0,4,7,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step422580 : Forces 13 101 15 [1,5,0,8,14,10,12,3,0,4,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step422581 : Forces 13 101 15 [1,5,0,8,0,10,12,3,14,4,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step385010 : Forces 13 101 14 [1,5,0,8,0,10,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422579⟩, True.intro⟩, step422580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314589 : Forces 13 101 13 [1,5,0,8,0,10,12,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385010
  decide +kernel

theorem step314590 : Forces 13 101 13 [1,5,0,8,0,10,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221326 : Forces 13 101 12 [1,5,0,8,0,10,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314587⟩, True.intro⟩, step314588⟩, True.intro⟩, step314589⟩, True.intro⟩, step314590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143377 : Forces 13 101 11 [1,5,0,8,0,10,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221326
  decide +kernel

theorem step143378 : Forces 13 101 11 [1,5,0,8,0,0,10,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143379 : Forces 13 101 11 [1,5,0,8,0,0,0,3,10,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82584 : Forces 13 101 10 [1,5,0,8,0,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step143374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143375⟩, True.intro⟩, step143376⟩, step143377⟩, step143378⟩, True.intro⟩, step143379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39594 : Forces 13 101 9 [1,5,0,8,0,0,0,3,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step82584
  decide +kernel

theorem step143380 : Forces 13 101 11 [1,5,0,0,8,0,0,3,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step143381 : Forces 13 101 11 [1,5,10,0,8,0,0,3,0,4,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0xa9294113463142108),(3334,p 0x3c63182108)] ?_
  decide +kernel

theorem step314591 : Forces 13 101 13 [1,5,0,10,8,0,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step314592 : Forces 13 101 13 [1,5,12,10,8,0,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422582 : Forces 13 101 15 [1,5,0,10,8,12,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422583 : Forces 13 101 15 [1,5,14,10,8,12,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step440407 : Forces 13 101 16 [1,5,0,10,8,12,14,3,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440408 : Forces 13 101 16 [1,5,15,10,8,12,14,3,0,4,7,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step440409 : Forces 13 101 16 [1,5,0,10,8,12,14,3,15,4,7,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step422584 : Forces 13 101 15 [1,5,0,10,8,12,14,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step440407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422585 : Forces 13 101 15 [1,5,0,10,8,12,0,3,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step385011 : Forces 13 101 14 [1,5,0,10,8,12,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422584⟩, True.intro⟩, step422585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314593 : Forces 13 101 13 [1,5,0,10,8,12,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385011
  decide +kernel

theorem step422586 : Forces 13 101 15 [1,5,0,10,8,0,12,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step422587 : Forces 13 101 15 [1,5,14,10,8,0,12,3,0,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143188)] ?_
  decide +kernel

theorem step447776 : Forces 13 101 17 [1,5,0,10,8,14,12,3,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447777 : Forces 13 101 17 [1,5,16,10,8,14,12,3,0,4,7,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step447778 : Forces 13 101 17 [1,5,0,10,8,14,12,3,16,4,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step440410 : Forces 13 101 16 [1,5,0,10,8,14,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step447776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422588 : Forces 13 101 15 [1,5,0,10,8,14,12,3,0,4,7,2] [] Required := by
  refine advance 6 8 ?_ step440410
  decide +kernel

theorem step422589 : Forces 13 101 15 [1,5,0,10,8,0,12,3,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step385012 : Forces 13 101 14 [1,5,0,10,8,0,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422587⟩, True.intro⟩, True.intro⟩, step422588⟩, True.intro⟩, True.intro⟩, step422589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314594 : Forces 13 101 13 [1,5,0,10,8,0,12,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385012
  decide +kernel

theorem step314595 : Forces 13 101 13 [1,5,0,10,8,0,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step221327 : Forces 13 101 12 [1,5,0,10,8,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314592⟩, True.intro⟩, True.intro⟩, step314593⟩, step314594⟩, True.intro⟩, step314595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143382 : Forces 13 101 11 [1,5,0,10,8,0,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221327
  decide +kernel

theorem step314596 : Forces 13 101 13 [1,5,0,0,8,10,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314597 : Forces 13 101 13 [1,5,12,0,8,10,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422590 : Forces 13 101 15 [1,5,0,12,8,10,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422591 : Forces 13 101 15 [1,5,14,12,8,10,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step440411 : Forces 13 101 16 [1,5,0,12,8,10,14,3,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440412 : Forces 13 101 16 [1,5,15,12,8,10,14,3,0,4,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step440413 : Forces 13 101 16 [1,5,0,12,8,10,14,3,15,4,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step422592 : Forces 13 101 15 [1,5,0,12,8,10,14,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step440411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422593 : Forces 13 101 15 [1,5,0,12,8,10,0,3,14,4,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step385013 : Forces 13 101 14 [1,5,0,12,8,10,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422592⟩, True.intro⟩, step422593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314598 : Forces 13 101 13 [1,5,0,12,8,10,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385013
  decide +kernel

theorem step422594 : Forces 13 101 15 [1,5,0,0,8,10,12,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step422595 : Forces 13 101 15 [1,5,14,0,8,10,12,3,0,4,7,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step422596 : Forces 13 101 15 [1,5,0,14,8,10,12,3,0,4,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step422597 : Forces 13 101 15 [1,5,0,0,8,10,12,3,14,4,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step385014 : Forces 13 101 14 [1,5,0,0,8,10,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422595⟩, step422596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314599 : Forces 13 101 13 [1,5,0,0,8,10,12,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385014
  decide +kernel

theorem step314600 : Forces 13 101 13 [1,5,0,0,8,10,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step221328 : Forces 13 101 12 [1,5,0,0,8,10,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314597⟩, step314598⟩, True.intro⟩, True.intro⟩, step314599⟩, True.intro⟩, step314600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143383 : Forces 13 101 11 [1,5,0,0,8,10,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221328
  decide +kernel

theorem step143384 : Forces 13 101 11 [1,5,0,0,8,0,10,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143385 : Forces 13 101 11 [1,5,0,0,8,0,0,3,10,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82585 : Forces 13 101 10 [1,5,0,0,8,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step143380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143381⟩, step143382⟩, True.intro⟩, step143383⟩, step143384⟩, True.intro⟩, step143385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39595 : Forces 13 101 9 [1,5,0,0,8,0,0,3,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step82585
  decide +kernel

theorem step143386 : Forces 13 101 11 [1,5,0,0,0,8,0,3,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step143387 : Forces 13 101 11 [1,5,10,0,0,8,0,3,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step314601 : Forces 13 101 13 [1,5,0,10,0,8,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422598 : Forces 13 101 15 [1,5,12,10,0,8,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422599 : Forces 13 101 15 [1,5,12,10,14,8,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step422600 : Forces 13 101 15 [1,5,12,10,0,8,14,3,0,4,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422601 : Forces 13 101 15 [1,5,12,10,0,8,0,3,14,4,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step385015 : Forces 13 101 14 [1,5,12,10,0,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422599⟩, True.intro⟩, step422600⟩, True.intro⟩, step422601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314602 : Forces 13 101 13 [1,5,12,10,0,8,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385015
  decide +kernel

theorem step422602 : Forces 13 101 15 [1,5,0,10,12,8,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422603 : Forces 13 101 15 [1,5,14,10,12,8,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step422604 : Forces 13 101 15 [1,5,0,10,12,8,14,3,0,4,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step422605 : Forces 13 101 15 [1,5,0,10,12,8,0,3,14,4,7,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step385016 : Forces 13 101 14 [1,5,0,10,12,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422604⟩, True.intro⟩, step422605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314603 : Forces 13 101 13 [1,5,0,10,12,8,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385016
  decide +kernel

theorem step422606 : Forces 13 101 15 [1,5,0,10,0,8,12,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422607 : Forces 13 101 15 [1,5,14,10,0,8,12,3,0,4,7,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step447779 : Forces 13 101 17 [1,5,0,10,14,8,12,3,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447780 : Forces 13 101 17 [1,5,16,10,14,8,12,3,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step447781 : Forces 13 101 17 [1,5,0,10,14,8,12,3,16,4,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step440414 : Forces 13 101 16 [1,5,0,10,14,8,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step447779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422608 : Forces 13 101 15 [1,5,0,10,14,8,12,3,0,4,7,2] [] Required := by
  refine advance 6 8 ?_ step440414
  decide +kernel

theorem step422609 : Forces 13 101 15 [1,5,0,10,0,8,12,3,14,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step385017 : Forces 13 101 14 [1,5,0,10,0,8,12,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422607⟩, True.intro⟩, step422608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314604 : Forces 13 101 13 [1,5,0,10,0,8,12,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385017
  decide +kernel

theorem step314605 : Forces 13 101 13 [1,5,0,10,0,8,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221329 : Forces 13 101 12 [1,5,0,10,0,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314602⟩, True.intro⟩, step314603⟩, True.intro⟩, step314604⟩, True.intro⟩, step314605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143388 : Forces 13 101 11 [1,5,0,10,0,8,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221329
  decide +kernel

theorem step314606 : Forces 13 101 13 [1,5,0,0,10,8,0,3,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314607 : Forces 13 101 13 [1,5,12,0,10,8,0,3,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422610 : Forces 13 101 15 [1,5,0,12,10,8,0,3,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440415 : Forces 13 101 16 [1,5,14,12,10,8,0,3,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440416 : Forces 13 101 16 [1,5,14,12,10,8,15,3,0,4,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step440417 : Forces 13 101 16 [1,5,14,12,10,8,0,3,15,4,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step422611 : Forces 13 101 15 [1,5,14,12,10,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step440415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440416⟩, True.intro⟩, step440417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422612 : Forces 13 101 15 [1,5,0,12,10,8,14,3,0,4,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step422613 : Forces 13 101 15 [1,5,0,12,10,8,0,3,14,4,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step385018 : Forces 13 101 14 [1,5,0,12,10,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step422610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422612⟩, True.intro⟩, step422613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314608 : Forces 13 101 13 [1,5,0,12,10,8,0,3,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step385018
  decide +kernel

theorem step314609 : Forces 13 101 13 [1,5,0,0,10,8,12,3,0,4,7,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b1c318818c2),(1,p 0x1218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step314610 : Forces 13 101 13 [1,5,0,0,10,8,0,3,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step221330 : Forces 13 101 12 [1,5,0,0,10,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step314606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314607⟩, step314608⟩, True.intro⟩, True.intro⟩, step314609⟩, True.intro⟩, step314610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143389 : Forces 13 101 11 [1,5,0,0,10,8,0,3,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step221330
  decide +kernel

theorem step143390 : Forces 13 101 11 [1,5,0,0,0,8,10,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143391 : Forces 13 101 11 [1,5,0,0,0,8,0,3,10,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82586 : Forces 13 101 10 [1,5,0,0,0,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step143386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143387⟩, step143388⟩, step143389⟩, True.intro⟩, step143390⟩, True.intro⟩, step143391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39596 : Forces 13 101 9 [1,5,0,0,0,8,0,3,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step82586
  decide +kernel

theorem step39597 : Forces 13 101 9 [1,5,0,0,0,0,8,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39598 : Forces 13 101 9 [1,5,0,0,0,0,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17823 : Forces 13 101 8 [1,5,0,0,0,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39593⟩, step39594⟩, step39595⟩, step39596⟩, step39597⟩, True.intro⟩, step39598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
