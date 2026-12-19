import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32937 : Forces 13 101 9 [1,3,0,7,0,0,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step32938 : Forces 13 101 9 [1,3,8,7,0,0,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step70638 : Forces 13 101 10 [1,3,0,7,8,0,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70639 : Forces 13 101 10 [1,3,9,7,8,0,6,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step70640 : Forces 13 101 10 [1,3,0,7,8,9,6,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step70641 : Forces 13 101 10 [1,3,0,7,8,0,6,5,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step128393 : Forces 13 101 11 [1,3,0,7,8,0,6,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128394 : Forces 13 101 11 [1,3,10,7,8,0,6,5,0,9,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128395 : Forces 13 101 11 [1,3,0,7,8,10,6,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128396 : Forces 13 101 11 [1,3,0,7,8,0,6,5,10,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step371771 : Forces 13 101 14 [1,3,0,7,8,0,6,5,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371772 : Forces 13 101 14 [1,3,13,7,8,0,6,5,0,9,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step371773 : Forces 13 101 14 [1,3,0,7,8,13,6,5,0,9,10,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step371774 : Forces 13 101 14 [1,3,0,7,8,0,6,5,13,9,10,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293557 : Forces 13 101 13 [1,3,0,7,8,0,6,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step371771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371772⟩, True.intro⟩, True.intro⟩, step371773⟩, True.intro⟩, True.intro⟩, step371774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202953 : Forces 13 101 12 [1,3,0,7,8,0,6,5,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step293557
  decide +kernel

theorem step128397 : Forces 13 101 11 [1,3,0,7,8,0,6,5,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step202953
  decide +kernel

theorem step70642 : Forces 13 101 10 [1,3,0,7,8,0,6,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128394⟩, True.intro⟩, True.intro⟩, step128395⟩, True.intro⟩, True.intro⟩, step128396⟩, True.intro⟩, step128397⟩, True.intro⟩
  decide +kernel

theorem step70643 : Forces 13 101 10 [1,3,0,7,8,0,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32939 : Forces 13 101 9 [1,3,0,7,8,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70639⟩, True.intro⟩, True.intro⟩, step70640⟩, True.intro⟩, True.intro⟩, step70641⟩, step70642⟩, step70643⟩, True.intro⟩
  decide +kernel

theorem step70644 : Forces 13 101 10 [1,3,0,7,0,8,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70645 : Forces 13 101 10 [1,3,9,7,0,8,6,5,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 19 ?_
  decide +kernel

theorem step70646 : Forces 13 101 10 [1,3,0,7,9,8,6,5,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step70647 : Forces 13 101 10 [1,3,0,7,0,8,6,5,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step128398 : Forces 13 101 11 [1,3,0,7,0,8,6,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128399 : Forces 13 101 11 [1,3,10,7,0,8,6,5,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step128400 : Forces 13 101 11 [1,3,0,7,10,8,6,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128401 : Forces 13 101 11 [1,3,0,7,0,8,6,5,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step128402 : Forces 13 101 11 [1,3,0,7,0,8,6,5,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step70648 : Forces 13 101 10 [1,3,0,7,0,8,6,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128399⟩, True.intro⟩, step128400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128401⟩, True.intro⟩, step128402⟩, True.intro⟩
  decide +kernel

theorem step70649 : Forces 13 101 10 [1,3,0,7,0,8,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32940 : Forces 13 101 9 [1,3,0,7,0,8,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70645⟩, True.intro⟩, step70646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70647⟩, step70648⟩, step70649⟩, True.intro⟩
  decide +kernel

theorem step70650 : Forces 13 101 10 [1,3,0,7,0,0,6,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70651 : Forces 13 101 10 [1,3,9,7,0,0,6,5,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step70652 : Forces 13 101 10 [1,3,0,7,9,0,6,5,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70653 : Forces 13 101 10 [1,3,0,7,0,9,6,5,8,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70654 : Forces 13 101 10 [1,3,0,7,0,0,6,5,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70655 : Forces 13 101 10 [1,3,0,7,0,0,6,5,8,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32941 : Forces 13 101 9 [1,3,0,7,0,0,6,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step70650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70651⟩, True.intro⟩, step70652⟩, step70653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70654⟩, step70655⟩, True.intro⟩
  decide +kernel

theorem step70656 : Forces 13 101 10 [1,3,0,7,0,0,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70657 : Forces 13 101 10 [1,3,9,7,0,0,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step128403 : Forces 13 101 11 [1,3,0,7,9,0,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128404 : Forces 13 101 11 [1,3,10,7,9,0,6,5,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128405 : Forces 13 101 11 [1,3,0,7,9,10,6,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step128406 : Forces 13 101 11 [1,3,0,7,9,0,6,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371775 : Forces 13 101 14 [1,3,0,7,9,0,6,5,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371776 : Forces 13 101 14 [1,3,13,7,9,0,6,5,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step415442 : Forces 13 101 15 [1,3,0,7,9,13,6,5,0,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415443 : Forces 13 101 15 [1,3,14,7,9,13,6,5,0,8,10,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step415444 : Forces 13 101 15 [1,3,0,7,9,13,6,5,14,8,10,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step371777 : Forces 13 101 14 [1,3,0,7,9,13,6,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step415442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371778 : Forces 13 101 14 [1,3,0,7,9,0,6,5,13,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step293558 : Forces 13 101 13 [1,3,0,7,9,0,6,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step371775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371776⟩, True.intro⟩, True.intro⟩, step371777⟩, True.intro⟩, True.intro⟩, step371778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202954 : Forces 13 101 12 [1,3,0,7,9,0,6,5,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step293558
  decide +kernel

theorem step128407 : Forces 13 101 11 [1,3,0,7,9,0,6,5,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step202954
  decide +kernel

theorem step70658 : Forces 13 101 10 [1,3,0,7,9,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128404⟩, True.intro⟩, True.intro⟩, step128405⟩, True.intro⟩, True.intro⟩, step128406⟩, True.intro⟩, step128407⟩, True.intro⟩
  decide +kernel

theorem step128408 : Forces 13 101 11 [1,3,0,7,0,9,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128409 : Forces 13 101 11 [1,3,10,7,0,9,6,5,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step128410 : Forces 13 101 11 [1,3,0,7,10,9,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128411 : Forces 13 101 11 [1,3,0,7,0,9,6,5,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128412 : Forces 13 101 11 [1,3,0,7,0,9,6,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step70659 : Forces 13 101 10 [1,3,0,7,0,9,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128409⟩, True.intro⟩, step128410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128411⟩, True.intro⟩, step128412⟩, True.intro⟩
  decide +kernel

theorem step70660 : Forces 13 101 10 [1,3,0,7,0,0,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70661 : Forces 13 101 10 [1,3,0,7,0,0,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32942 : Forces 13 101 9 [1,3,0,7,0,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70657⟩, True.intro⟩, step70658⟩, step70659⟩, True.intro⟩, True.intro⟩, step70660⟩, True.intro⟩, step70661⟩, True.intro⟩
  decide +kernel

theorem step70662 : Forces 13 101 10 [1,3,0,7,0,0,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70663 : Forces 13 101 10 [1,3,9,7,0,0,6,5,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step293559 : Forces 13 101 13 [1,3,0,7,9,0,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293560 : Forces 13 101 13 [1,3,12,7,9,0,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step371779 : Forces 13 101 14 [1,3,0,7,9,12,6,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371780 : Forces 13 101 14 [1,3,13,7,9,12,6,5,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step371781 : Forces 13 101 14 [1,3,0,7,9,12,6,5,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371782 : Forces 13 101 14 [1,3,0,7,9,12,6,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293561 : Forces 13 101 13 [1,3,0,7,9,12,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371781⟩, step371782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371783 : Forces 13 101 14 [1,3,0,7,9,0,6,5,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371784 : Forces 13 101 14 [1,3,13,7,9,0,6,5,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step415445 : Forces 13 101 15 [1,3,0,7,9,13,6,5,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415446 : Forces 13 101 15 [1,3,14,7,9,13,6,5,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415447 : Forces 13 101 15 [1,3,0,7,9,13,6,5,12,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step371785 : Forces 13 101 14 [1,3,0,7,9,13,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step415445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371786 : Forces 13 101 14 [1,3,0,7,9,0,6,5,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293562 : Forces 13 101 13 [1,3,0,7,9,0,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step371783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371784⟩, True.intro⟩, True.intro⟩, step371785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371787 : Forces 13 101 14 [1,3,0,7,9,0,6,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371788 : Forces 13 101 14 [1,3,13,7,9,0,6,5,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step371789 : Forces 13 101 14 [1,3,0,7,9,13,6,5,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step415448 : Forces 13 101 15 [1,3,0,7,9,0,6,5,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415449 : Forces 13 101 15 [1,3,14,7,9,0,6,5,13,12,8,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step415450 : Forces 13 101 15 [1,3,0,7,9,14,6,5,13,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step371790 : Forces 13 101 14 [1,3,0,7,9,0,6,5,13,12,8,2] [] Required := by
  refine splitGap ?_ step415448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415449⟩, True.intro⟩, True.intro⟩, step415450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293563 : Forces 13 101 13 [1,3,0,7,9,0,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step371787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371788⟩, True.intro⟩, True.intro⟩, step371789⟩, True.intro⟩, True.intro⟩, step371790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202955 : Forces 13 101 12 [1,3,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293560⟩, True.intro⟩, True.intro⟩, step293561⟩, True.intro⟩, True.intro⟩, step293562⟩, step293563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128413 : Forces 13 101 11 [1,3,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202955
  decide +kernel

theorem step70664 : Forces 13 101 10 [1,3,0,7,9,0,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128413
  decide +kernel

theorem step293564 : Forces 13 101 13 [1,3,0,7,0,9,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step293565 : Forces 13 101 13 [1,3,12,7,0,9,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371791 : Forces 13 101 14 [1,3,0,7,12,9,6,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371792 : Forces 13 101 14 [1,3,13,7,12,9,6,5,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step415451 : Forces 13 101 15 [1,3,0,7,12,9,6,5,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415452 : Forces 13 101 15 [1,3,14,7,12,9,6,5,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415453 : Forces 13 101 15 [1,3,0,7,12,9,6,5,13,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step371793 : Forces 13 101 14 [1,3,0,7,12,9,6,5,13,0,8,2] [] Required := by
  refine splitGap ?_ step415451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371794 : Forces 13 101 14 [1,3,0,7,12,9,6,5,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step293566 : Forces 13 101 13 [1,3,0,7,12,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371793⟩, step371794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371795 : Forces 13 101 14 [1,3,0,7,0,9,6,5,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371796 : Forces 13 101 14 [1,3,13,7,0,9,6,5,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371797 : Forces 13 101 14 [1,3,0,7,13,9,6,5,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step371798 : Forces 13 101 14 [1,3,0,7,0,9,6,5,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293567 : Forces 13 101 13 [1,3,0,7,0,9,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step371795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371796⟩, True.intro⟩, step371797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293568 : Forces 13 101 13 [1,3,0,7,0,9,6,5,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step202956 : Forces 13 101 12 [1,3,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293565⟩, True.intro⟩, step293566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293567⟩, step293568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128414 : Forces 13 101 11 [1,3,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202956
  decide +kernel

theorem step70665 : Forces 13 101 10 [1,3,0,7,0,9,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128414
  decide +kernel

theorem step293569 : Forces 13 101 13 [1,3,0,7,0,0,6,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293570 : Forces 13 101 13 [1,3,12,7,0,0,6,5,9,0,8,2] [] Required := by
  refine priced 10001 [(1429,p 0x64a5248962948),(2857,p 0xa5287962948),(1428,p 0xa528294a)] ?_
  decide +kernel

theorem step371799 : Forces 13 101 14 [1,3,0,7,12,0,6,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371800 : Forces 13 101 14 [1,3,13,7,12,0,6,5,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step371801 : Forces 13 101 14 [1,3,0,7,12,13,6,5,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step371802 : Forces 13 101 14 [1,3,0,7,12,0,6,5,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293571 : Forces 13 101 13 [1,3,0,7,12,0,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371800⟩, True.intro⟩, True.intro⟩, step371801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371803 : Forces 13 101 14 [1,3,0,7,0,12,6,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371804 : Forces 13 101 14 [1,3,13,7,0,12,6,5,9,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step371805 : Forces 13 101 14 [1,3,0,7,13,12,6,5,9,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step371806 : Forces 13 101 14 [1,3,0,7,0,12,6,5,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293572 : Forces 13 101 13 [1,3,0,7,0,12,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371804⟩, True.intro⟩, step371805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293573 : Forces 13 101 13 [1,3,0,7,0,0,6,5,9,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step202957 : Forces 13 101 12 [1,3,0,7,0,0,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293570⟩, True.intro⟩, step293571⟩, step293572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128415 : Forces 13 101 11 [1,3,0,7,0,0,6,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202957
  decide +kernel

theorem step70666 : Forces 13 101 10 [1,3,0,7,0,0,6,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128415
  decide +kernel

theorem step293574 : Forces 13 101 13 [1,3,0,7,0,0,6,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step293575 : Forces 13 101 13 [1,3,12,7,0,0,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293576 : Forces 13 101 13 [1,3,0,7,12,0,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step371807 : Forces 13 101 14 [1,3,0,7,0,12,6,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371808 : Forces 13 101 14 [1,3,13,7,0,12,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step415454 : Forces 13 101 15 [1,3,0,7,13,12,6,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415455 : Forces 13 101 15 [1,3,14,7,13,12,6,5,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415456 : Forces 13 101 15 [1,3,0,7,13,12,6,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371809 : Forces 13 101 14 [1,3,0,7,13,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step415454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371810 : Forces 13 101 14 [1,3,0,7,0,12,6,5,13,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step293577 : Forces 13 101 13 [1,3,0,7,0,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step371807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371808⟩, True.intro⟩, step371809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293578 : Forces 13 101 13 [1,3,0,7,0,0,6,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202958 : Forces 13 101 12 [1,3,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293575⟩, True.intro⟩, step293576⟩, step293577⟩, True.intro⟩, True.intro⟩, step293578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128416 : Forces 13 101 11 [1,3,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step202958
  decide +kernel

theorem step70667 : Forces 13 101 10 [1,3,0,7,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128416
  decide +kernel

theorem step32943 : Forces 13 101 9 [1,3,0,7,0,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70663⟩, True.intro⟩, step70664⟩, step70665⟩, True.intro⟩, True.intro⟩, step70666⟩, step70667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14605 : Forces 13 101 8 [1,3,0,7,0,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32938⟩, True.intro⟩, step32939⟩, step32940⟩, True.intro⟩, True.intro⟩, step32941⟩, step32942⟩, step32943⟩, True.intro⟩
  decide +kernel

end Pure13L101
