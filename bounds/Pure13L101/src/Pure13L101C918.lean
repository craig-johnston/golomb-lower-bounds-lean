import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32965 : Forces 13 101 9 [1,3,0,0,0,0,6,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step32966 : Forces 13 101 9 [1,3,8,0,0,0,6,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step70716 : Forces 13 101 10 [1,3,0,8,0,0,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70717 : Forces 13 101 10 [1,3,9,8,0,0,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step128453 : Forces 13 101 11 [1,3,0,8,9,0,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128454 : Forces 13 101 11 [1,3,10,8,9,0,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128455 : Forces 13 101 11 [1,3,0,8,9,10,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128456 : Forces 13 101 11 [1,3,0,8,9,0,6,5,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128457 : Forces 13 101 11 [1,3,0,8,9,0,6,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70718 : Forces 13 101 10 [1,3,0,8,9,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128454⟩, True.intro⟩, True.intro⟩, step128455⟩, True.intro⟩, True.intro⟩, step128456⟩, True.intro⟩, step128457⟩, True.intro⟩
  decide +kernel

theorem step128458 : Forces 13 101 11 [1,3,0,8,0,9,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128459 : Forces 13 101 11 [1,3,10,8,0,9,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step128460 : Forces 13 101 11 [1,3,0,8,10,9,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128461 : Forces 13 101 11 [1,3,0,8,0,9,6,5,10,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step371856 : Forces 13 101 14 [1,3,0,8,0,9,6,5,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371857 : Forces 13 101 14 [1,3,13,8,0,9,6,5,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step415490 : Forces 13 101 15 [1,3,0,8,13,9,6,5,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415491 : Forces 13 101 15 [1,3,14,8,13,9,6,5,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415492 : Forces 13 101 15 [1,3,0,8,13,9,6,5,14,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371858 : Forces 13 101 14 [1,3,0,8,13,9,6,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step415490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371859 : Forces 13 101 14 [1,3,0,8,0,9,6,5,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step293608 : Forces 13 101 13 [1,3,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step371856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371857⟩, True.intro⟩, step371858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202968 : Forces 13 101 12 [1,3,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step293608
  decide +kernel

theorem step128462 : Forces 13 101 11 [1,3,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step202968
  decide +kernel

theorem step70719 : Forces 13 101 10 [1,3,0,8,0,9,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128459⟩, True.intro⟩, step128460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128461⟩, True.intro⟩, step128462⟩, True.intro⟩
  decide +kernel

theorem step70720 : Forces 13 101 10 [1,3,0,8,0,0,6,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70721 : Forces 13 101 10 [1,3,0,8,0,0,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32967 : Forces 13 101 9 [1,3,0,8,0,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70717⟩, True.intro⟩, step70718⟩, step70719⟩, True.intro⟩, True.intro⟩, step70720⟩, True.intro⟩, step70721⟩, True.intro⟩
  decide +kernel

theorem step70722 : Forces 13 101 10 [1,3,0,0,8,0,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128463 : Forces 13 101 11 [1,3,9,0,8,0,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step128464 : Forces 13 101 11 [1,3,9,10,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128465 : Forces 13 101 11 [1,3,9,0,8,10,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8a94940949c58841842082102),(1666,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128466 : Forces 13 101 11 [1,3,9,0,8,0,6,5,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step128467 : Forces 13 101 11 [1,3,9,0,8,0,6,5,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70723 : Forces 13 101 10 [1,3,9,0,8,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128464⟩, True.intro⟩, step128465⟩, True.intro⟩, True.intro⟩, step128466⟩, True.intro⟩, step128467⟩, True.intro⟩
  decide +kernel

theorem step128468 : Forces 13 101 11 [1,3,0,9,8,0,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128469 : Forces 13 101 11 [1,3,10,9,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128470 : Forces 13 101 11 [1,3,0,9,8,10,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128471 : Forces 13 101 11 [1,3,0,9,8,0,6,5,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128472 : Forces 13 101 11 [1,3,0,9,8,0,6,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70724 : Forces 13 101 10 [1,3,0,9,8,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128469⟩, True.intro⟩, True.intro⟩, step128470⟩, True.intro⟩, True.intro⟩, step128471⟩, True.intro⟩, step128472⟩, True.intro⟩
  decide +kernel

theorem step128473 : Forces 13 101 11 [1,3,0,0,8,9,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128474 : Forces 13 101 11 [1,3,10,0,8,9,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8a94940949c58841842082102),(1666,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128475 : Forces 13 101 11 [1,3,0,10,8,9,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128476 : Forces 13 101 11 [1,3,0,0,8,9,6,5,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128477 : Forces 13 101 11 [1,3,0,0,8,9,6,5,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step70725 : Forces 13 101 10 [1,3,0,0,8,9,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128474⟩, step128475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128476⟩, True.intro⟩, step128477⟩, True.intro⟩
  decide +kernel

theorem step70726 : Forces 13 101 10 [1,3,0,0,8,0,6,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step70727 : Forces 13 101 10 [1,3,0,0,8,0,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32968 : Forces 13 101 9 [1,3,0,0,8,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70723⟩, step70724⟩, True.intro⟩, step70725⟩, True.intro⟩, True.intro⟩, step70726⟩, True.intro⟩, step70727⟩, True.intro⟩
  decide +kernel

theorem step70728 : Forces 13 101 10 [1,3,0,0,0,8,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70729 : Forces 13 101 10 [1,3,9,0,0,8,6,5,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step128478 : Forces 13 101 11 [1,3,0,9,0,8,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128479 : Forces 13 101 11 [1,3,10,9,0,8,6,5,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step128480 : Forces 13 101 11 [1,3,0,9,10,8,6,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step128481 : Forces 13 101 11 [1,3,0,9,0,8,6,5,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step128482 : Forces 13 101 11 [1,3,0,9,0,8,6,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70730 : Forces 13 101 10 [1,3,0,9,0,8,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128479⟩, True.intro⟩, step128480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128481⟩, True.intro⟩, step128482⟩, True.intro⟩
  decide +kernel

theorem step128483 : Forces 13 101 11 [1,3,0,0,9,8,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128484 : Forces 13 101 11 [1,3,10,0,9,8,6,5,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step128485 : Forces 13 101 11 [1,3,0,10,9,8,6,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step128486 : Forces 13 101 11 [1,3,0,0,9,8,6,5,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128487 : Forces 13 101 11 [1,3,0,0,9,8,6,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70731 : Forces 13 101 10 [1,3,0,0,9,8,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128484⟩, step128485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128486⟩, True.intro⟩, step128487⟩, True.intro⟩
  decide +kernel

theorem step70732 : Forces 13 101 10 [1,3,0,0,0,8,6,5,9,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step70733 : Forces 13 101 10 [1,3,0,0,0,8,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32969 : Forces 13 101 9 [1,3,0,0,0,8,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70729⟩, step70730⟩, step70731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70732⟩, True.intro⟩, step70733⟩, True.intro⟩
  decide +kernel

theorem step32970 : Forces 13 101 9 [1,3,0,0,0,0,6,5,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70734 : Forces 13 101 10 [1,3,0,0,0,0,6,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step70735 : Forces 13 101 10 [1,3,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step293609 : Forces 13 101 13 [1,3,0,9,0,0,6,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step293610 : Forces 13 101 13 [1,3,12,9,0,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371860 : Forces 13 101 14 [1,3,0,9,12,0,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371861 : Forces 13 101 14 [1,3,13,9,12,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415493 : Forces 13 101 15 [1,3,0,9,12,13,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415494 : Forces 13 101 15 [1,3,14,9,12,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415495 : Forces 13 101 15 [1,3,0,9,12,13,6,5,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step371862 : Forces 13 101 14 [1,3,0,9,12,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step415493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371863 : Forces 13 101 14 [1,3,0,9,12,0,6,5,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step293611 : Forces 13 101 13 [1,3,0,9,12,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371861⟩, True.intro⟩, True.intro⟩, step371862⟩, True.intro⟩, True.intro⟩, step371863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371864 : Forces 13 101 14 [1,3,0,9,0,12,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371865 : Forces 13 101 14 [1,3,13,9,0,12,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415496 : Forces 13 101 15 [1,3,0,9,13,12,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415497 : Forces 13 101 15 [1,3,14,9,13,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415498 : Forces 13 101 15 [1,3,0,9,13,12,6,5,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step371866 : Forces 13 101 14 [1,3,0,9,13,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step415496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371867 : Forces 13 101 14 [1,3,0,9,0,12,6,5,13,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step293612 : Forces 13 101 13 [1,3,0,9,0,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371865⟩, True.intro⟩, step371866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293613 : Forces 13 101 13 [1,3,0,9,0,0,6,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202969 : Forces 13 101 12 [1,3,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step293609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293610⟩, True.intro⟩, step293611⟩, step293612⟩, True.intro⟩, True.intro⟩, step293613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128488 : Forces 13 101 11 [1,3,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step202969
  decide +kernel

theorem step70736 : Forces 13 101 10 [1,3,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128488
  decide +kernel

theorem step293614 : Forces 13 101 13 [1,3,0,0,9,0,6,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step293615 : Forces 13 101 13 [1,3,12,0,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371868 : Forces 13 101 14 [1,3,0,12,9,0,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371869 : Forces 13 101 14 [1,3,13,12,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415499 : Forces 13 101 15 [1,3,0,12,9,13,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415500 : Forces 13 101 15 [1,3,14,12,9,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415501 : Forces 13 101 15 [1,3,0,12,9,13,6,5,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step371870 : Forces 13 101 14 [1,3,0,12,9,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step415499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371871 : Forces 13 101 14 [1,3,0,12,9,0,6,5,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step293616 : Forces 13 101 13 [1,3,0,12,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371869⟩, True.intro⟩, True.intro⟩, step371870⟩, True.intro⟩, True.intro⟩, step371871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371872 : Forces 13 101 14 [1,3,0,0,9,12,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step371873 : Forces 13 101 14 [1,3,13,0,9,12,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415502 : Forces 13 101 15 [1,3,0,13,9,12,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415503 : Forces 13 101 15 [1,3,14,13,9,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415504 : Forces 13 101 15 [1,3,0,13,9,12,6,5,14,7,8,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step371874 : Forces 13 101 14 [1,3,0,13,9,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step415502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371875 : Forces 13 101 14 [1,3,0,0,9,12,6,5,13,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step293617 : Forces 13 101 13 [1,3,0,0,9,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371873⟩, step371874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293618 : Forces 13 101 13 [1,3,0,0,9,0,6,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202970 : Forces 13 101 12 [1,3,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step293614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293615⟩, step293616⟩, True.intro⟩, step293617⟩, True.intro⟩, True.intro⟩, step293618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128489 : Forces 13 101 11 [1,3,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step202970
  decide +kernel

theorem step70737 : Forces 13 101 10 [1,3,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128489
  decide +kernel

theorem step70738 : Forces 13 101 10 [1,3,0,0,0,9,6,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step70739 : Forces 13 101 10 [1,3,0,0,0,0,6,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step32971 : Forces 13 101 9 [1,3,0,0,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step70734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70735⟩, step70736⟩, step70737⟩, step70738⟩, True.intro⟩, True.intro⟩, step70739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14609 : Forces 13 101 8 [1,3,0,0,0,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step32965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32966⟩, step32967⟩, step32968⟩, step32969⟩, True.intro⟩, True.intro⟩, step32970⟩, True.intro⟩, step32971⟩, True.intro⟩
  decide +kernel

theorem step32972 : Forces 13 101 9 [1,3,0,0,0,0,6,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step32973 : Forces 13 101 9 [1,3,8,0,0,0,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step128490 : Forces 13 101 11 [1,3,0,8,0,0,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128491 : Forces 13 101 11 [1,3,10,8,0,0,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step293619 : Forces 13 101 13 [1,3,0,8,10,0,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371876 : Forces 13 101 14 [1,3,12,8,10,0,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step371877 : Forces 13 101 14 [1,3,12,8,10,13,6,5,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step371878 : Forces 13 101 14 [1,3,12,8,10,0,6,5,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step371879 : Forces 13 101 14 [1,3,12,8,10,0,6,5,0,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step293620 : Forces 13 101 13 [1,3,12,8,10,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371877⟩, True.intro⟩, True.intro⟩, step371878⟩, step371879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293621 : Forces 13 101 13 [1,3,0,8,10,12,6,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step371880 : Forces 13 101 14 [1,3,0,8,10,0,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371881 : Forces 13 101 14 [1,3,13,8,10,0,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371882 : Forces 13 101 14 [1,3,0,8,10,13,6,5,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step415505 : Forces 13 101 15 [1,3,0,8,10,0,6,5,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415506 : Forces 13 101 15 [1,3,14,8,10,0,6,5,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step415507 : Forces 13 101 15 [1,3,0,8,10,14,6,5,12,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step371883 : Forces 13 101 14 [1,3,0,8,10,0,6,5,12,13,7,2] [] Required := by
  refine splitGap ?_ step415505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415506⟩, True.intro⟩, True.intro⟩, step415507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293622 : Forces 13 101 13 [1,3,0,8,10,0,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371881⟩, True.intro⟩, True.intro⟩, step371882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371884 : Forces 13 101 14 [1,3,0,8,10,0,6,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371885 : Forces 13 101 14 [1,3,13,8,10,0,6,5,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step371886 : Forces 13 101 14 [1,3,0,8,10,13,6,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step371887 : Forces 13 101 14 [1,3,0,8,10,0,6,5,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step293623 : Forces 13 101 13 [1,3,0,8,10,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step371884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371885⟩, True.intro⟩, True.intro⟩, step371886⟩, True.intro⟩, True.intro⟩, step371887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202971 : Forces 13 101 12 [1,3,0,8,10,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293620⟩, True.intro⟩, True.intro⟩, step293621⟩, True.intro⟩, True.intro⟩, step293622⟩, step293623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128492 : Forces 13 101 11 [1,3,0,8,10,0,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202971
  decide +kernel

theorem step293624 : Forces 13 101 13 [1,3,0,8,0,10,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step293625 : Forces 13 101 13 [1,3,12,8,0,10,6,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step371888 : Forces 13 101 14 [1,3,0,8,12,10,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371889 : Forces 13 101 14 [1,3,13,8,12,10,6,5,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step415508 : Forces 13 101 15 [1,3,0,8,12,10,6,5,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415509 : Forces 13 101 15 [1,3,14,8,12,10,6,5,13,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415510 : Forces 13 101 15 [1,3,0,8,12,10,6,5,13,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step371890 : Forces 13 101 14 [1,3,0,8,12,10,6,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step415508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371891 : Forces 13 101 14 [1,3,0,8,12,10,6,5,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step293626 : Forces 13 101 13 [1,3,0,8,12,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371890⟩, step371891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371892 : Forces 13 101 14 [1,3,0,8,0,10,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371893 : Forces 13 101 14 [1,3,13,8,0,10,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371894 : Forces 13 101 14 [1,3,0,8,13,10,6,5,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step415511 : Forces 13 101 15 [1,3,0,8,0,10,6,5,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415512 : Forces 13 101 15 [1,3,14,8,0,10,6,5,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step415513 : Forces 13 101 15 [1,3,0,8,14,10,6,5,12,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step371895 : Forces 13 101 14 [1,3,0,8,0,10,6,5,12,13,7,2] [] Required := by
  refine splitGap ?_ step415511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415512⟩, True.intro⟩, step415513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293627 : Forces 13 101 13 [1,3,0,8,0,10,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371893⟩, True.intro⟩, step371894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293628 : Forces 13 101 13 [1,3,0,8,0,10,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202972 : Forces 13 101 12 [1,3,0,8,0,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293625⟩, True.intro⟩, step293626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293627⟩, step293628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128493 : Forces 13 101 11 [1,3,0,8,0,10,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202972
  decide +kernel

theorem step293629 : Forces 13 101 13 [1,3,0,8,0,0,6,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293630 : Forces 13 101 13 [1,3,12,8,0,0,6,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step371896 : Forces 13 101 14 [1,3,0,8,12,0,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371897 : Forces 13 101 14 [1,3,13,8,12,0,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step415514 : Forces 13 101 15 [1,3,0,8,12,13,6,5,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415515 : Forces 13 101 15 [1,3,14,8,12,13,6,5,10,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step415516 : Forces 13 101 15 [1,3,0,8,12,13,6,5,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step371898 : Forces 13 101 14 [1,3,0,8,12,13,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step415514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371899 : Forces 13 101 14 [1,3,0,8,12,0,6,5,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293631 : Forces 13 101 13 [1,3,0,8,12,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371897⟩, True.intro⟩, True.intro⟩, step371898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371900 : Forces 13 101 14 [1,3,0,8,0,12,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371901 : Forces 13 101 14 [1,3,13,8,0,12,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step371902 : Forces 13 101 14 [1,3,0,8,13,12,6,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step371903 : Forces 13 101 14 [1,3,0,8,0,12,6,5,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step293632 : Forces 13 101 13 [1,3,0,8,0,12,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371901⟩, True.intro⟩, step371902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293633 : Forces 13 101 13 [1,3,0,8,0,0,6,5,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step202973 : Forces 13 101 12 [1,3,0,8,0,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293630⟩, True.intro⟩, step293631⟩, step293632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128494 : Forces 13 101 11 [1,3,0,8,0,0,6,5,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202973
  decide +kernel

theorem step293634 : Forces 13 101 13 [1,3,0,8,0,0,6,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step293635 : Forces 13 101 13 [1,3,12,8,0,0,6,5,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step371904 : Forces 13 101 14 [1,3,0,8,12,0,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371905 : Forces 13 101 14 [1,3,13,8,12,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371906 : Forces 13 101 14 [1,3,0,8,12,13,6,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step371907 : Forces 13 101 14 [1,3,0,8,12,0,6,5,13,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step293636 : Forces 13 101 13 [1,3,0,8,12,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371905⟩, True.intro⟩, True.intro⟩, step371906⟩, True.intro⟩, True.intro⟩, step371907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371908 : Forces 13 101 14 [1,3,0,8,0,12,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371909 : Forces 13 101 14 [1,3,13,8,0,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step415517 : Forces 13 101 15 [1,3,0,8,13,12,6,5,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415518 : Forces 13 101 15 [1,3,14,8,13,12,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415519 : Forces 13 101 15 [1,3,0,8,13,12,6,5,14,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371910 : Forces 13 101 14 [1,3,0,8,13,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step415517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371911 : Forces 13 101 14 [1,3,0,8,0,12,6,5,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step293637 : Forces 13 101 13 [1,3,0,8,0,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371909⟩, True.intro⟩, step371910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293638 : Forces 13 101 13 [1,3,0,8,0,0,6,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202974 : Forces 13 101 12 [1,3,0,8,0,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step293634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293635⟩, True.intro⟩, step293636⟩, step293637⟩, True.intro⟩, True.intro⟩, step293638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128495 : Forces 13 101 11 [1,3,0,8,0,0,6,5,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step202974
  decide +kernel

theorem step70740 : Forces 13 101 10 [1,3,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128491⟩, True.intro⟩, step128492⟩, step128493⟩, True.intro⟩, True.intro⟩, step128494⟩, step128495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32974 : Forces 13 101 9 [1,3,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70740
  decide +kernel

theorem step128496 : Forces 13 101 11 [1,3,0,0,8,0,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128497 : Forces 13 101 11 [1,3,10,0,8,0,6,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step293639 : Forces 13 101 13 [1,3,0,10,8,0,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371912 : Forces 13 101 14 [1,3,12,10,8,0,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step371913 : Forces 13 101 14 [1,3,12,10,8,13,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e)] ?_
  decide +kernel

theorem step371914 : Forces 13 101 14 [1,3,12,10,8,0,6,5,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step371915 : Forces 13 101 14 [1,3,12,10,8,0,6,5,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step293640 : Forces 13 101 13 [1,3,12,10,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371913⟩, True.intro⟩, True.intro⟩, step371914⟩, step371915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293641 : Forces 13 101 13 [1,3,0,10,8,12,6,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step371916 : Forces 13 101 14 [1,3,0,10,8,0,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371917 : Forces 13 101 14 [1,3,13,10,8,0,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step415520 : Forces 13 101 15 [1,3,0,10,8,13,6,5,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415521 : Forces 13 101 15 [1,3,14,10,8,13,6,5,12,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415522 : Forces 13 101 15 [1,3,0,10,8,13,6,5,12,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step371918 : Forces 13 101 14 [1,3,0,10,8,13,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step415520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415523 : Forces 13 101 15 [1,3,0,10,8,0,6,5,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415524 : Forces 13 101 15 [1,3,14,10,8,0,6,5,12,13,7,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step415525 : Forces 13 101 15 [1,3,0,10,8,14,6,5,12,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step371919 : Forces 13 101 14 [1,3,0,10,8,0,6,5,12,13,7,2] [] Required := by
  refine splitGap ?_ step415523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415524⟩, True.intro⟩, True.intro⟩, step415525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293642 : Forces 13 101 13 [1,3,0,10,8,0,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371917⟩, True.intro⟩, True.intro⟩, step371918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371920 : Forces 13 101 14 [1,3,0,10,8,0,6,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step415526 : Forces 13 101 15 [1,3,13,10,8,0,6,5,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436968 : Forces 13 101 16 [1,3,13,10,8,14,6,5,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step436969 : Forces 13 101 16 [1,3,13,10,8,14,6,5,15,12,7,2] [] Required := by
  refine collision 1 5 8 11 34 ?_
  decide +kernel

theorem step415527 : Forces 13 101 15 [1,3,13,10,8,14,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step436968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415528 : Forces 13 101 15 [1,3,13,10,8,0,6,5,14,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371921 : Forces 13 101 14 [1,3,13,10,8,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step415526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415527⟩, True.intro⟩, True.intro⟩, step415528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371922 : Forces 13 101 14 [1,3,0,10,8,13,6,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step371923 : Forces 13 101 14 [1,3,0,10,8,0,6,5,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step293643 : Forces 13 101 13 [1,3,0,10,8,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step371920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371921⟩, True.intro⟩, True.intro⟩, step371922⟩, True.intro⟩, True.intro⟩, step371923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202975 : Forces 13 101 12 [1,3,0,10,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293640⟩, True.intro⟩, True.intro⟩, step293641⟩, True.intro⟩, True.intro⟩, step293642⟩, step293643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128498 : Forces 13 101 11 [1,3,0,10,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202975
  decide +kernel

theorem step293644 : Forces 13 101 13 [1,3,0,0,8,10,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step293645 : Forces 13 101 13 [1,3,12,0,8,10,6,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step371924 : Forces 13 101 14 [1,3,0,12,8,10,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371925 : Forces 13 101 14 [1,3,13,12,8,10,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step371926 : Forces 13 101 14 [1,3,0,12,8,10,6,5,13,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step371927 : Forces 13 101 14 [1,3,0,12,8,10,6,5,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293646 : Forces 13 101 13 [1,3,0,12,8,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371926⟩, step371927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371928 : Forces 13 101 14 [1,3,0,0,8,10,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371929 : Forces 13 101 14 [1,3,13,0,8,10,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371930 : Forces 13 101 14 [1,3,0,13,8,10,6,5,12,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371931 : Forces 13 101 14 [1,3,0,0,8,10,6,5,12,13,7,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step293647 : Forces 13 101 13 [1,3,0,0,8,10,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371929⟩, step371930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293648 : Forces 13 101 13 [1,3,0,0,8,10,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202976 : Forces 13 101 12 [1,3,0,0,8,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293645⟩, step293646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293647⟩, step293648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128499 : Forces 13 101 11 [1,3,0,0,8,10,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202976
  decide +kernel

theorem step293649 : Forces 13 101 13 [1,3,0,0,8,0,6,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step293650 : Forces 13 101 13 [1,3,12,0,8,0,6,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step371932 : Forces 13 101 14 [1,3,0,12,8,0,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415529 : Forces 13 101 15 [1,3,13,12,8,0,6,5,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415530 : Forces 13 101 15 [1,3,13,12,8,14,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step415531 : Forces 13 101 15 [1,3,13,12,8,0,6,5,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step371933 : Forces 13 101 14 [1,3,13,12,8,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step415529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371934 : Forces 13 101 14 [1,3,0,12,8,13,6,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step371935 : Forces 13 101 14 [1,3,0,12,8,0,6,5,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293651 : Forces 13 101 13 [1,3,0,12,8,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371933⟩, True.intro⟩, True.intro⟩, step371934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371936 : Forces 13 101 14 [1,3,0,0,8,12,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415532 : Forces 13 101 15 [1,3,13,0,8,12,6,5,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415533 : Forces 13 101 15 [1,3,13,14,8,12,6,5,10,0,7,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step415534 : Forces 13 101 15 [1,3,13,0,8,12,6,5,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step371937 : Forces 13 101 14 [1,3,13,0,8,12,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step415532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371938 : Forces 13 101 14 [1,3,0,13,8,12,6,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step371939 : Forces 13 101 14 [1,3,0,0,8,12,6,5,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step293652 : Forces 13 101 13 [1,3,0,0,8,12,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371937⟩, step371938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293653 : Forces 13 101 13 [1,3,0,0,8,0,6,5,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step202977 : Forces 13 101 12 [1,3,0,0,8,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293650⟩, step293651⟩, True.intro⟩, step293652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128500 : Forces 13 101 11 [1,3,0,0,8,0,6,5,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202977
  decide +kernel

theorem step293654 : Forces 13 101 13 [1,3,0,0,8,0,6,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step371940 : Forces 13 101 14 [1,3,12,0,8,0,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step415535 : Forces 13 101 15 [1,3,12,13,8,0,6,5,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step415536 : Forces 13 101 15 [1,3,12,13,8,14,6,5,0,10,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step415537 : Forces 13 101 15 [1,3,12,13,8,0,6,5,14,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371941 : Forces 13 101 14 [1,3,12,13,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step415535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415536⟩, True.intro⟩, True.intro⟩, step415537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371942 : Forces 13 101 14 [1,3,12,0,8,13,6,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step371943 : Forces 13 101 14 [1,3,12,0,8,0,6,5,13,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step293655 : Forces 13 101 13 [1,3,12,0,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371941⟩, True.intro⟩, step371942⟩, True.intro⟩, True.intro⟩, step371943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371944 : Forces 13 101 14 [1,3,0,12,8,0,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371945 : Forces 13 101 14 [1,3,13,12,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371946 : Forces 13 101 14 [1,3,0,12,8,13,6,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step371947 : Forces 13 101 14 [1,3,0,12,8,0,6,5,13,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step293656 : Forces 13 101 13 [1,3,0,12,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371945⟩, True.intro⟩, True.intro⟩, step371946⟩, True.intro⟩, True.intro⟩, step371947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371948 : Forces 13 101 14 [1,3,0,0,8,12,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step371949 : Forces 13 101 14 [1,3,13,0,8,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step415538 : Forces 13 101 15 [1,3,0,13,8,12,6,5,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415539 : Forces 13 101 15 [1,3,14,13,8,12,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415540 : Forces 13 101 15 [1,3,0,13,8,12,6,5,14,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371950 : Forces 13 101 14 [1,3,0,13,8,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step415538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371951 : Forces 13 101 14 [1,3,0,0,8,12,6,5,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step293657 : Forces 13 101 13 [1,3,0,0,8,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371949⟩, step371950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293658 : Forces 13 101 13 [1,3,0,0,8,0,6,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202978 : Forces 13 101 12 [1,3,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step293654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293655⟩, step293656⟩, True.intro⟩, step293657⟩, True.intro⟩, True.intro⟩, step293658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128501 : Forces 13 101 11 [1,3,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step202978
  decide +kernel

theorem step70741 : Forces 13 101 10 [1,3,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128497⟩, step128498⟩, True.intro⟩, step128499⟩, True.intro⟩, True.intro⟩, step128500⟩, step128501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32975 : Forces 13 101 9 [1,3,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70741
  decide +kernel

end Pure13L101
