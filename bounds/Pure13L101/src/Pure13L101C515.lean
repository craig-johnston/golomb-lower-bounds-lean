import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29363 : Forces 13 101 9 [1,5,0,0,0,0,7,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step29364 : Forces 13 101 9 [1,5,8,0,0,0,7,4,0,2,0,3] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c8a268a41852082902),(1,p 0x3262d454a4a089e58841842082102),(2,p 0xc98b5152528226962106)] ?_
  decide +kernel

theorem step62466 : Forces 13 101 10 [1,5,0,8,0,0,7,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62467 : Forces 13 101 10 [1,5,9,8,0,0,7,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62468 : Forces 13 101 10 [1,5,0,8,9,0,7,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step115173 : Forces 13 101 11 [1,5,0,8,0,9,7,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115174 : Forces 13 101 11 [1,5,10,8,0,9,7,4,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step115175 : Forces 13 101 11 [1,5,0,8,10,9,7,4,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step115176 : Forces 13 101 11 [1,5,0,8,0,9,7,4,10,2,0,3] [] Required := by
  refine collision 5 7 7 10 16 ?_
  decide +kernel

theorem step115177 : Forces 13 101 11 [1,5,0,8,0,9,7,4,0,2,10,3] [] Required := by
  refine priced 9997 [(714,p 0x64c4a0624e292622414834518828c2),(1429,p 0x529418c6),(1428,p 0x18c6)] ?_
  decide +kernel

theorem step62469 : Forces 13 101 10 [1,5,0,8,0,9,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115174⟩, True.intro⟩, step115175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115176⟩, True.intro⟩, step115177⟩, True.intro⟩
  decide +kernel

theorem step62470 : Forces 13 101 10 [1,5,0,8,0,0,7,4,9,2,0,3] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step62471 : Forces 13 101 10 [1,5,0,8,0,0,7,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step29365 : Forces 13 101 9 [1,5,0,8,0,0,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62467⟩, True.intro⟩, step62468⟩, step62469⟩, True.intro⟩, True.intro⟩, step62470⟩, True.intro⟩, step62471⟩, True.intro⟩
  decide +kernel

theorem step62472 : Forces 13 101 10 [1,5,0,0,8,0,7,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115178 : Forces 13 101 11 [1,5,9,0,8,0,7,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step115179 : Forces 13 101 11 [1,5,9,10,8,0,7,4,0,2,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c83143188),(1153,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step115180 : Forces 13 101 11 [1,5,9,0,8,10,7,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step115181 : Forces 13 101 11 [1,5,9,0,8,0,7,4,10,2,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step115182 : Forces 13 101 11 [1,5,9,0,8,0,7,4,0,2,10,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step62473 : Forces 13 101 10 [1,5,9,0,8,0,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115179⟩, True.intro⟩, step115180⟩, True.intro⟩, True.intro⟩, step115181⟩, True.intro⟩, step115182⟩, True.intro⟩
  decide +kernel

theorem step62474 : Forces 13 101 10 [1,5,0,9,8,0,7,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62475 : Forces 13 101 10 [1,5,0,0,8,9,7,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62476 : Forces 13 101 10 [1,5,0,0,8,0,7,4,9,2,0,3] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step62477 : Forces 13 101 10 [1,5,0,0,8,0,7,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step29366 : Forces 13 101 9 [1,5,0,0,8,0,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62473⟩, step62474⟩, True.intro⟩, step62475⟩, True.intro⟩, True.intro⟩, step62476⟩, True.intro⟩, step62477⟩, True.intro⟩
  decide +kernel

theorem step62478 : Forces 13 101 10 [1,5,0,0,0,8,7,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62479 : Forces 13 101 10 [1,5,9,0,0,8,7,4,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step115183 : Forces 13 101 11 [1,5,0,9,0,8,7,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115184 : Forces 13 101 11 [1,5,10,9,0,8,7,4,0,2,0,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step115185 : Forces 13 101 11 [1,5,0,9,10,8,7,4,0,2,0,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step115186 : Forces 13 101 11 [1,5,0,9,0,8,7,4,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115187 : Forces 13 101 11 [1,5,0,9,0,8,7,4,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62480 : Forces 13 101 10 [1,5,0,9,0,8,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115184⟩, True.intro⟩, step115185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115186⟩, True.intro⟩, step115187⟩, True.intro⟩
  decide +kernel

theorem step62481 : Forces 13 101 10 [1,5,0,0,9,8,7,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62482 : Forces 13 101 10 [1,5,0,0,0,8,7,4,9,2,0,3] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step62483 : Forces 13 101 10 [1,5,0,0,0,8,7,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step29367 : Forces 13 101 9 [1,5,0,0,0,8,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62479⟩, step62480⟩, step62481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62482⟩, True.intro⟩, step62483⟩, True.intro⟩
  decide +kernel

theorem step29368 : Forces 13 101 9 [1,5,0,0,0,0,7,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step29369 : Forces 13 101 9 [1,5,0,0,0,0,7,4,0,2,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step13450 : Forces 13 101 8 [1,5,0,0,0,0,7,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29364⟩, step29365⟩, step29366⟩, step29367⟩, True.intro⟩, True.intro⟩, step29368⟩, True.intro⟩, step29369⟩, True.intro⟩
  decide +kernel

theorem step13451 : Forces 13 101 8 [1,5,0,0,0,0,0,4,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step13452 : Forces 13 101 8 [1,5,0,0,0,0,0,4,0,2,7,3] [] Required := by
  refine priced 9 [(1,p 0x3262504d144d2c418820c2),(2,p 0x79a59218c6)] ?_
  decide +kernel

theorem step2478 : Forces 13 101 6 [1,0,5,0,0,0,0,4,0,2,0,3] [] Required := by
  refine priced 10000 [(833,p 0x19316a32625055144d1883162882),(834,p 0x64c5a8525245134910830e1882)] ?_
  decide +kernel

theorem step6339 : Forces 13 101 7 [1,0,0,5,0,0,0,4,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step29370 : Forces 13 101 9 [1,6,0,5,0,0,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29371 : Forces 13 101 9 [1,6,8,5,0,0,0,4,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0aa288e520528c2944),(588,p 0xc98b51729282289e3148),(589,p 0x3262d429292279a2948)] ?_
  decide +kernel

theorem step29372 : Forces 13 101 9 [1,6,0,5,8,0,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62484 : Forces 13 101 10 [1,6,0,5,0,8,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62485 : Forces 13 101 10 [1,6,9,5,0,8,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62486 : Forces 13 101 10 [1,6,0,5,9,8,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62487 : Forces 13 101 10 [1,6,0,5,0,8,9,4,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62488 : Forces 13 101 10 [1,6,0,5,0,8,0,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115188 : Forces 13 101 11 [1,6,0,5,0,8,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115189 : Forces 13 101 11 [1,6,10,5,0,8,0,4,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step115190 : Forces 13 101 11 [1,6,0,5,10,8,0,4,0,2,9,3] [] Required := by
  refine priced 10004 [(198,p 0x64c4a0a92730839441c83c618830c2),(495,p 0x64c4a0a92730839441c834518828c2),(198,p 0x64c4a0a90730839441c834518828c2),(50,p 0x1931282241cc34518828c2)] ?_
  decide +kernel

theorem step115191 : Forces 13 101 11 [1,6,0,5,0,8,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115192 : Forces 13 101 11 [1,6,0,5,0,8,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62489 : Forces 13 101 10 [1,6,0,5,0,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115189⟩, True.intro⟩, step115190⟩, True.intro⟩, step115191⟩, True.intro⟩, step115192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29373 : Forces 13 101 9 [1,6,0,5,0,8,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62485⟩, True.intro⟩, step62486⟩, True.intro⟩, step62487⟩, True.intro⟩, step62488⟩, True.intro⟩, step62489⟩, True.intro⟩
  decide +kernel

theorem step62490 : Forces 13 101 10 [1,6,0,5,0,0,8,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62491 : Forces 13 101 10 [1,6,9,5,0,0,8,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62492 : Forces 13 101 10 [1,6,0,5,9,0,8,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62493 : Forces 13 101 10 [1,6,0,5,0,9,8,4,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62494 : Forces 13 101 10 [1,6,0,5,0,0,8,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step62495 : Forces 13 101 10 [1,6,0,5,0,0,8,4,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29374 : Forces 13 101 9 [1,6,0,5,0,0,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62491⟩, True.intro⟩, step62492⟩, step62493⟩, True.intro⟩, True.intro⟩, step62494⟩, True.intro⟩, step62495⟩, True.intro⟩
  decide +kernel

theorem step29375 : Forces 13 101 9 [1,6,0,5,0,0,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step62496 : Forces 13 101 10 [1,6,0,5,0,0,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62497 : Forces 13 101 10 [1,6,9,5,0,0,0,4,0,2,8,3] [] Required := by
  refine priced 9999 [(588,p 0x1931282689a2948),(2353,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step62498 : Forces 13 101 10 [1,6,0,5,9,0,0,4,0,2,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834518828c2),(334,p 0xc989415448314398834518828c2),(333,p 0xc98941544831439882c518828c2),(333,p 0x44631818c6),(667,p 0x318c)] ?_
  decide +kernel

theorem step270664 : Forces 13 101 13 [1,6,0,5,0,9,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270665 : Forces 13 101 13 [1,6,12,5,0,9,0,4,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409215 : Forces 13 101 15 [1,6,0,5,12,9,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409216 : Forces 13 101 15 [1,6,14,5,12,9,0,4,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step434400 : Forces 13 101 16 [1,6,0,5,12,9,14,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434401 : Forces 13 101 16 [1,6,15,5,12,9,14,4,0,2,8,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step434402 : Forces 13 101 16 [1,6,0,5,12,9,14,4,15,2,8,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step409217 : Forces 13 101 15 [1,6,0,5,12,9,14,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409218 : Forces 13 101 15 [1,6,0,5,12,9,0,4,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359175 : Forces 13 101 14 [1,6,0,5,12,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409217⟩, True.intro⟩, step409218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270666 : Forces 13 101 13 [1,6,0,5,12,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359175
  decide +kernel

theorem step409219 : Forces 13 101 15 [1,6,0,5,0,9,12,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409220 : Forces 13 101 15 [1,6,14,5,0,9,12,4,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step434403 : Forces 13 101 16 [1,6,0,5,14,9,12,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434404 : Forces 13 101 16 [1,6,15,5,14,9,12,4,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step434405 : Forces 13 101 16 [1,6,0,5,14,9,12,4,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409221 : Forces 13 101 15 [1,6,0,5,14,9,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409222 : Forces 13 101 15 [1,6,0,5,0,9,12,4,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359176 : Forces 13 101 14 [1,6,0,5,0,9,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409220⟩, True.intro⟩, step409221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270667 : Forces 13 101 13 [1,6,0,5,0,9,12,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359176
  decide +kernel

theorem step270668 : Forces 13 101 13 [1,6,0,5,0,9,0,4,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182873 : Forces 13 101 12 [1,6,0,5,0,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270665⟩, True.intro⟩, step270666⟩, True.intro⟩, step270667⟩, True.intro⟩, step270668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115193 : Forces 13 101 11 [1,6,0,5,0,9,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182873
  decide +kernel

theorem step62499 : Forces 13 101 10 [1,6,0,5,0,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115193
  decide +kernel

theorem step62500 : Forces 13 101 10 [1,6,0,5,0,0,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62501 : Forces 13 101 10 [1,6,0,5,0,0,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29376 : Forces 13 101 9 [1,6,0,5,0,0,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62497⟩, True.intro⟩, step62498⟩, step62499⟩, step62500⟩, True.intro⟩, step62501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13453 : Forces 13 101 8 [1,6,0,5,0,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29371⟩, True.intro⟩, step29372⟩, step29373⟩, step29374⟩, True.intro⟩, step29375⟩, True.intro⟩, step29376⟩, True.intro⟩
  decide +kernel

theorem step6340 : Forces 13 101 7 [1,6,0,5,0,0,0,4,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13453
  decide +kernel

theorem step6341 : Forces 13 101 7 [1,0,6,5,0,0,0,4,0,2,0,3] [] Required := by
  refine priced 9998 [(339,p 0xc98b51931282eaa2414818a3162882),(169,p 0xc98b51931282a9a2394818a3162882),(678,p 0xc98b51529282289a314814a3122082),(255,p 0x64c5a8a94941144b14a4122082),(84,p 0xc98b51134b14a40e1882)] ?_
  decide +kernel

theorem step6342 : Forces 13 101 7 [1,0,0,5,6,0,0,4,0,2,0,3] [] Required := by
  refine priced 42 [(1,p 0xc98b51931282e990628831079a3082),(1,p 0xc98b51931282e89062883106962882),(1,p 0xc98b51931282a89062883106962882),(1,p 0xc98b51931282689062873105962882)] ?_
  decide +kernel

theorem step13454 : Forces 13 101 8 [1,0,0,5,0,6,0,4,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13455 : Forces 13 101 8 [1,7,0,5,0,6,0,4,0,2,0,3] [] Required := by
  refine priced 10002 [(147,p 0x64c5a8c98941728e622414834618830c2),(147,p 0x64c5a8c98941728e622414834518828c2),(147,p 0x64c5a8c98941528e622414834518828c2),(883,p 0x64c5a8b94941120e61e314824418820c2),(1764,p 0x5ad6)] ?_
  decide +kernel

theorem step13456 : Forces 13 101 8 [1,0,7,5,0,6,0,4,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13457 : Forces 13 101 8 [1,0,0,5,7,6,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13458 : Forces 13 101 8 [1,0,0,5,0,6,7,4,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13459 : Forces 13 101 8 [1,0,0,5,0,6,0,4,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step29377 : Forces 13 101 9 [1,0,0,5,0,6,0,4,0,2,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step29378 : Forces 13 101 9 [1,8,0,5,0,6,0,4,0,2,7,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29379 : Forces 13 101 9 [1,0,8,5,0,6,0,4,0,2,7,3] [] Required := by
  refine priced 10002 [(312,p 0xc98941524e622414818a3162882),(313,p 0xc98941324e622314818a3122082),(312,p 0xb94941320e61a314814a3122082),(313,p 0x5494a0890730d18a4122082),(313,p 0x4c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step29380 : Forces 13 101 9 [1,0,0,5,8,6,0,4,0,2,7,3] [] Required := by
  refine priced 10000 [(395,p 0xc98941728e610728839069a3082),(131,p 0xc98941728e61072883906962882),(395,p 0xc98941120e61072883906962882)] ?_
  decide +kernel

theorem step29381 : Forces 13 101 9 [1,0,0,5,0,6,8,4,0,2,7,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step29382 : Forces 13 101 9 [1,0,0,5,0,6,0,4,8,2,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13460 : Forces 13 101 8 [1,0,0,5,0,6,0,4,0,2,7,3] [] Required := by
  refine splitGap ?_ step29377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29378⟩, step29379⟩, True.intro⟩, step29380⟩, True.intro⟩, step29381⟩, True.intro⟩, step29382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6343 : Forces 13 101 7 [1,0,0,5,0,6,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step13454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13455⟩, step13456⟩, True.intro⟩, step13457⟩, True.intro⟩, step13458⟩, True.intro⟩, step13459⟩, True.intro⟩, step13460⟩, True.intro⟩
  decide +kernel

theorem step6344 : Forces 13 101 7 [1,0,0,5,0,0,6,4,0,2,0,3] [] Required := by
  refine priced 10000 [(31,p 0xc98b519312818939544829089e3882),(251,p 0xc98b51931281893954482906962882),(422,p 0xc98b51931281693914482905962882),(470,p 0x64c5a8a9294113452904922082),(375,p 0x3262d43c529438a1082)] ?_
  decide +kernel

theorem step6345 : Forces 13 101 7 [1,0,0,5,0,0,0,4,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step6346 : Forces 13 101 7 [1,0,0,5,0,0,0,4,0,2,6,3] [] Required := by
  refine priced 10005 [(245,p 0x3262506554482906962882),(353,p 0x3262505514482906962882),(435,p 0x325a504513462905922082),(326,p 0x3cd2c529038a1082),(652,p 0x3c631838a1082),(326,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step2479 : Forces 13 101 6 [1,0,0,5,0,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step6339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6340⟩, step6341⟩, True.intro⟩, step6342⟩, step6343⟩, step6344⟩, True.intro⟩, step6345⟩, True.intro⟩, step6346⟩, True.intro⟩
  decide +kernel

end Pure13L101
