import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41620 : Forces 13 101 9 [1,5,0,0,7,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step86018 : Forces 13 101 10 [1,5,8,0,7,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step86019 : Forces 13 101 10 [1,5,8,9,7,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step147275 : Forces 13 101 11 [1,5,8,0,7,9,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147276 : Forces 13 101 11 [1,5,8,10,7,9,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147277 : Forces 13 101 11 [1,5,8,0,7,9,10,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step147278 : Forces 13 101 11 [1,5,8,0,7,9,0,4,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147279 : Forces 13 101 11 [1,5,8,0,7,9,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step86020 : Forces 13 101 10 [1,5,8,0,7,9,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147276⟩, True.intro⟩, True.intro⟩, step147277⟩, True.intro⟩, step147278⟩, True.intro⟩, step147279⟩, True.intro⟩
  decide +kernel

theorem step86021 : Forces 13 101 10 [1,5,8,0,7,0,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86022 : Forces 13 101 10 [1,5,8,0,7,0,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86023 : Forces 13 101 10 [1,5,8,0,7,0,0,4,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41621 : Forces 13 101 9 [1,5,8,0,7,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86019⟩, True.intro⟩, step86020⟩, step86021⟩, True.intro⟩, step86022⟩, True.intro⟩, step86023⟩, True.intro⟩
  decide +kernel

theorem step86024 : Forces 13 101 10 [1,5,0,8,7,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step86025 : Forces 13 101 10 [1,5,9,8,7,0,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step86026 : Forces 13 101 10 [1,5,0,8,7,9,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step86027 : Forces 13 101 10 [1,5,0,8,7,0,9,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step86028 : Forces 13 101 10 [1,5,0,8,7,0,0,4,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step147280 : Forces 13 101 11 [1,5,0,8,7,0,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step147281 : Forces 13 101 11 [1,5,10,8,7,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step387513 : Forces 13 101 14 [1,5,0,8,7,10,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387514 : Forces 13 101 14 [1,5,13,8,7,10,0,4,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x32525044839839ca),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step387515 : Forces 13 101 14 [1,5,0,8,7,10,13,4,0,3,9,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step387516 : Forces 13 101 14 [1,5,0,8,7,10,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318537 : Forces 13 101 13 [1,5,0,8,7,10,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387515⟩, True.intro⟩, step387516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225367 : Forces 13 101 12 [1,5,0,8,7,10,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318537
  decide +kernel

theorem step147282 : Forces 13 101 11 [1,5,0,8,7,10,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225367
  decide +kernel

theorem step147283 : Forces 13 101 11 [1,5,0,8,7,0,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147284 : Forces 13 101 11 [1,5,0,8,7,0,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86029 : Forces 13 101 10 [1,5,0,8,7,0,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147281⟩, True.intro⟩, True.intro⟩, step147282⟩, step147283⟩, True.intro⟩, step147284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41622 : Forces 13 101 9 [1,5,0,8,7,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86025⟩, True.intro⟩, True.intro⟩, step86026⟩, step86027⟩, True.intro⟩, step86028⟩, True.intro⟩, step86029⟩, True.intro⟩
  decide +kernel

theorem step86030 : Forces 13 101 10 [1,5,0,0,7,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step86031 : Forces 13 101 10 [1,5,9,0,7,8,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147285 : Forces 13 101 11 [1,5,0,9,7,8,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147286 : Forces 13 101 11 [1,5,10,9,7,8,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step147287 : Forces 13 101 11 [1,5,0,9,7,8,10,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step147288 : Forces 13 101 11 [1,5,0,9,7,8,0,4,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step147289 : Forces 13 101 11 [1,5,0,9,7,8,0,4,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86032 : Forces 13 101 10 [1,5,0,9,7,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147287⟩, True.intro⟩, step147288⟩, True.intro⟩, step147289⟩, True.intro⟩
  decide +kernel

theorem step86033 : Forces 13 101 10 [1,5,0,0,7,8,9,4,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step86034 : Forces 13 101 10 [1,5,0,0,7,8,0,4,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step147290 : Forces 13 101 11 [1,5,0,0,7,8,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147291 : Forces 13 101 11 [1,5,10,0,7,8,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step387517 : Forces 13 101 14 [1,5,0,10,7,8,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448282 : Forces 13 101 17 [1,5,13,10,7,8,0,4,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448283 : Forces 13 101 17 [1,5,13,10,7,8,16,4,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step448284 : Forces 13 101 17 [1,5,13,10,7,8,0,4,16,3,9,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step441354 : Forces 13 101 16 [1,5,13,10,7,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step448282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448283⟩, True.intro⟩, step448284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424311 : Forces 13 101 15 [1,5,13,10,7,8,0,4,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441354
  decide +kernel

theorem step387518 : Forces 13 101 14 [1,5,13,10,7,8,0,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424311
  decide +kernel

theorem step387519 : Forces 13 101 14 [1,5,0,10,7,8,13,4,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387520 : Forces 13 101 14 [1,5,0,10,7,8,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318538 : Forces 13 101 13 [1,5,0,10,7,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387519⟩, True.intro⟩, step387520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225368 : Forces 13 101 12 [1,5,0,10,7,8,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318538
  decide +kernel

theorem step147292 : Forces 13 101 11 [1,5,0,10,7,8,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225368
  decide +kernel

theorem step147293 : Forces 13 101 11 [1,5,0,0,7,8,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147294 : Forces 13 101 11 [1,5,0,0,7,8,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86035 : Forces 13 101 10 [1,5,0,0,7,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147291⟩, step147292⟩, True.intro⟩, True.intro⟩, step147293⟩, True.intro⟩, step147294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41623 : Forces 13 101 9 [1,5,0,0,7,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86031⟩, step86032⟩, True.intro⟩, True.intro⟩, step86033⟩, True.intro⟩, step86034⟩, True.intro⟩, step86035⟩, True.intro⟩
  decide +kernel

theorem step86036 : Forces 13 101 10 [1,5,0,0,7,0,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147295 : Forces 13 101 11 [1,5,9,0,7,0,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147296 : Forces 13 101 11 [1,5,9,10,7,0,8,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(476,p 0x19316a2a5250252722318a),(476,p 0xc98b5094a4398c),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step147297 : Forces 13 101 11 [1,5,9,0,7,10,8,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147298 : Forces 13 101 11 [1,5,9,0,7,0,8,4,10,3,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step147299 : Forces 13 101 11 [1,5,9,0,7,0,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86037 : Forces 13 101 10 [1,5,9,0,7,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147296⟩, True.intro⟩, step147297⟩, True.intro⟩, True.intro⟩, step147298⟩, True.intro⟩, step147299⟩, True.intro⟩
  decide +kernel

theorem step147300 : Forces 13 101 11 [1,5,0,9,7,0,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147301 : Forces 13 101 11 [1,5,10,9,7,0,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step147302 : Forces 13 101 11 [1,5,0,9,7,10,8,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step147303 : Forces 13 101 11 [1,5,0,9,7,0,8,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147304 : Forces 13 101 11 [1,5,0,9,7,0,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86038 : Forces 13 101 10 [1,5,0,9,7,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147301⟩, True.intro⟩, True.intro⟩, step147302⟩, True.intro⟩, True.intro⟩, step147303⟩, True.intro⟩, step147304⟩, True.intro⟩
  decide +kernel

theorem step147305 : Forces 13 101 11 [1,5,0,0,7,9,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step147306 : Forces 13 101 11 [1,5,10,0,7,9,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step147307 : Forces 13 101 11 [1,5,0,10,7,9,8,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147308 : Forces 13 101 11 [1,5,0,0,7,9,8,4,10,3,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step147309 : Forces 13 101 11 [1,5,0,0,7,9,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86039 : Forces 13 101 10 [1,5,0,0,7,9,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147306⟩, step147307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147308⟩, True.intro⟩, step147309⟩, True.intro⟩
  decide +kernel

theorem step86040 : Forces 13 101 10 [1,5,0,0,7,0,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86041 : Forces 13 101 10 [1,5,0,0,7,0,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41624 : Forces 13 101 9 [1,5,0,0,7,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86037⟩, step86038⟩, True.intro⟩, step86039⟩, True.intro⟩, True.intro⟩, step86040⟩, True.intro⟩, step86041⟩, True.intro⟩
  decide +kernel

theorem step41625 : Forces 13 101 9 [1,5,0,0,7,0,0,4,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step86042 : Forces 13 101 10 [1,5,0,0,7,0,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step86043 : Forces 13 101 10 [1,5,9,0,7,0,0,4,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x1494913463142908)] ?_
  decide +kernel

theorem step318539 : Forces 13 101 13 [1,5,0,9,7,0,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step318540 : Forces 13 101 13 [1,5,12,9,7,0,0,4,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step424312 : Forces 13 101 15 [1,5,0,9,7,12,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424313 : Forces 13 101 15 [1,5,14,9,7,12,0,4,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step441355 : Forces 13 101 16 [1,5,0,9,7,12,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441356 : Forces 13 101 16 [1,5,15,9,7,12,14,4,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step441357 : Forces 13 101 16 [1,5,0,9,7,12,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424314 : Forces 13 101 15 [1,5,0,9,7,12,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424315 : Forces 13 101 15 [1,5,0,9,7,12,0,4,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x54839841ca2c518828c2)] ?_
  decide +kernel

theorem step387521 : Forces 13 101 14 [1,5,0,9,7,12,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424314⟩, True.intro⟩, step424315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318541 : Forces 13 101 13 [1,5,0,9,7,12,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387521
  decide +kernel

theorem step318542 : Forces 13 101 13 [1,5,0,9,7,0,12,4,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step318543 : Forces 13 101 13 [1,5,0,9,7,0,0,4,12,3,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step225369 : Forces 13 101 12 [1,5,0,9,7,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318540⟩, True.intro⟩, True.intro⟩, step318541⟩, step318542⟩, True.intro⟩, step318543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147310 : Forces 13 101 11 [1,5,0,9,7,0,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225369
  decide +kernel

theorem step86044 : Forces 13 101 10 [1,5,0,9,7,0,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147310
  decide +kernel

theorem step318544 : Forces 13 101 13 [1,5,0,0,7,9,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424316 : Forces 13 101 15 [1,5,12,0,7,9,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step441358 : Forces 13 101 16 [1,5,12,14,7,9,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441359 : Forces 13 101 16 [1,5,12,14,7,9,15,4,0,3,8,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step441360 : Forces 13 101 16 [1,5,12,14,7,9,0,4,15,3,8,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step424317 : Forces 13 101 15 [1,5,12,14,7,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441359⟩, True.intro⟩, step441360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424318 : Forces 13 101 15 [1,5,12,0,7,9,14,4,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step424319 : Forces 13 101 15 [1,5,12,0,7,9,0,4,14,3,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387522 : Forces 13 101 14 [1,5,12,0,7,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424317⟩, True.intro⟩, True.intro⟩, step424318⟩, True.intro⟩, step424319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318545 : Forces 13 101 13 [1,5,12,0,7,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387522
  decide +kernel

theorem step424320 : Forces 13 101 15 [1,5,0,12,7,9,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424321 : Forces 13 101 15 [1,5,14,12,7,9,0,4,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step441361 : Forces 13 101 16 [1,5,0,12,7,9,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441362 : Forces 13 101 16 [1,5,15,12,7,9,14,4,0,3,8,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step441363 : Forces 13 101 16 [1,5,0,12,7,9,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424322 : Forces 13 101 15 [1,5,0,12,7,9,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424323 : Forces 13 101 15 [1,5,0,12,7,9,0,4,14,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0xa90730839439c82c518820c2),(588,p 0x44839839ca24418820c2),(589,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step387523 : Forces 13 101 14 [1,5,0,12,7,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424322⟩, True.intro⟩, step424323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318546 : Forces 13 101 13 [1,5,0,12,7,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387523
  decide +kernel

theorem step318547 : Forces 13 101 13 [1,5,0,0,7,9,12,4,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step318548 : Forces 13 101 13 [1,5,0,0,7,9,0,4,12,3,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step225370 : Forces 13 101 12 [1,5,0,0,7,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318545⟩, step318546⟩, True.intro⟩, True.intro⟩, step318547⟩, True.intro⟩, step318548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147311 : Forces 13 101 11 [1,5,0,0,7,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225370
  decide +kernel

theorem step86045 : Forces 13 101 10 [1,5,0,0,7,9,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147311
  decide +kernel

theorem step86046 : Forces 13 101 10 [1,5,0,0,7,0,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86047 : Forces 13 101 10 [1,5,0,0,7,0,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41626 : Forces 13 101 9 [1,5,0,0,7,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86043⟩, step86044⟩, True.intro⟩, step86045⟩, step86046⟩, True.intro⟩, step86047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18880 : Forces 13 101 8 [1,5,0,0,7,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41621⟩, step41622⟩, True.intro⟩, step41623⟩, step41624⟩, True.intro⟩, step41625⟩, True.intro⟩, step41626⟩, True.intro⟩
  decide +kernel

theorem step41627 : Forces 13 101 9 [1,5,0,0,0,7,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step86048 : Forces 13 101 10 [1,5,8,0,0,7,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step86049 : Forces 13 101 10 [1,5,8,9,0,7,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147312 : Forces 13 101 11 [1,5,8,0,9,7,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147313 : Forces 13 101 11 [1,5,8,10,9,7,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147314 : Forces 13 101 11 [1,5,8,0,9,7,10,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step147315 : Forces 13 101 11 [1,5,8,0,9,7,0,4,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147316 : Forces 13 101 11 [1,5,8,0,9,7,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step86050 : Forces 13 101 10 [1,5,8,0,9,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147313⟩, True.intro⟩, True.intro⟩, step147314⟩, True.intro⟩, step147315⟩, True.intro⟩, step147316⟩, True.intro⟩
  decide +kernel

theorem step86051 : Forces 13 101 10 [1,5,8,0,0,7,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86052 : Forces 13 101 10 [1,5,8,0,0,7,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86053 : Forces 13 101 10 [1,5,8,0,0,7,0,4,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41628 : Forces 13 101 9 [1,5,8,0,0,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86049⟩, step86050⟩, True.intro⟩, step86051⟩, True.intro⟩, step86052⟩, True.intro⟩, step86053⟩, True.intro⟩
  decide +kernel

theorem step86054 : Forces 13 101 10 [1,5,0,8,0,7,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86055 : Forces 13 101 10 [1,5,9,8,0,7,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147317 : Forces 13 101 11 [1,5,0,8,9,7,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147318 : Forces 13 101 11 [1,5,10,8,9,7,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step147319 : Forces 13 101 11 [1,5,0,8,9,7,10,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147320 : Forces 13 101 11 [1,5,0,8,9,7,0,4,10,3,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step225371 : Forces 13 101 12 [1,5,0,8,9,7,0,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step225372 : Forces 13 101 12 [1,5,11,8,9,7,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step225373 : Forces 13 101 12 [1,5,0,8,9,7,11,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step225374 : Forces 13 101 12 [1,5,0,8,9,7,0,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147321 : Forces 13 101 11 [1,5,0,8,9,7,0,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225373⟩, True.intro⟩, step225374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86056 : Forces 13 101 10 [1,5,0,8,9,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147319⟩, True.intro⟩, step147320⟩, True.intro⟩, step147321⟩, True.intro⟩
  decide +kernel

theorem step147322 : Forces 13 101 11 [1,5,0,8,0,7,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147323 : Forces 13 101 11 [1,5,10,8,0,7,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225375 : Forces 13 101 12 [1,5,0,8,10,7,9,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step225376 : Forces 13 101 12 [1,5,11,8,10,7,9,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step225377 : Forces 13 101 12 [1,5,0,8,10,7,9,4,11,3,0,2] [] Required := by
  refine collision 3 5 7 10 18 ?_
  decide +kernel

theorem step225378 : Forces 13 101 12 [1,5,0,8,10,7,9,4,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step147324 : Forces 13 101 11 [1,5,0,8,10,7,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225377⟩, True.intro⟩, step225378⟩, True.intro⟩
  decide +kernel

theorem step147325 : Forces 13 101 11 [1,5,0,8,0,7,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147326 : Forces 13 101 11 [1,5,0,8,0,7,9,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86057 : Forces 13 101 10 [1,5,0,8,0,7,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147323⟩, True.intro⟩, step147324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147325⟩, True.intro⟩, step147326⟩, True.intro⟩
  decide +kernel

theorem step86058 : Forces 13 101 10 [1,5,0,8,0,7,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147327 : Forces 13 101 11 [1,5,0,8,0,7,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147328 : Forces 13 101 11 [1,5,10,8,0,7,0,4,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step387524 : Forces 13 101 14 [1,5,0,8,10,7,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387525 : Forces 13 101 14 [1,5,13,8,10,7,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step387526 : Forces 13 101 14 [1,5,0,8,10,7,13,4,0,3,9,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step387527 : Forces 13 101 14 [1,5,0,8,10,7,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318549 : Forces 13 101 13 [1,5,0,8,10,7,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387526⟩, True.intro⟩, step387527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225379 : Forces 13 101 12 [1,5,0,8,10,7,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318549
  decide +kernel

theorem step147329 : Forces 13 101 11 [1,5,0,8,10,7,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225379
  decide +kernel

theorem step147330 : Forces 13 101 11 [1,5,0,8,0,7,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147331 : Forces 13 101 11 [1,5,0,8,0,7,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86059 : Forces 13 101 10 [1,5,0,8,0,7,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147328⟩, True.intro⟩, step147329⟩, True.intro⟩, step147330⟩, True.intro⟩, step147331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41629 : Forces 13 101 9 [1,5,0,8,0,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86055⟩, True.intro⟩, step86056⟩, True.intro⟩, step86057⟩, True.intro⟩, step86058⟩, True.intro⟩, step86059⟩, True.intro⟩
  decide +kernel

theorem step86060 : Forces 13 101 10 [1,5,0,0,8,7,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step86061 : Forces 13 101 10 [1,5,9,0,8,7,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147332 : Forces 13 101 11 [1,5,0,9,8,7,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147333 : Forces 13 101 11 [1,5,10,9,8,7,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step147334 : Forces 13 101 11 [1,5,0,9,8,7,10,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147335 : Forces 13 101 11 [1,5,0,9,8,7,0,4,10,3,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step147336 : Forces 13 101 11 [1,5,0,9,8,7,0,4,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86062 : Forces 13 101 10 [1,5,0,9,8,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147334⟩, True.intro⟩, step147335⟩, True.intro⟩, step147336⟩, True.intro⟩
  decide +kernel

theorem step86063 : Forces 13 101 10 [1,5,0,0,8,7,9,4,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step86064 : Forces 13 101 10 [1,5,0,0,8,7,0,4,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step147337 : Forces 13 101 11 [1,5,0,0,8,7,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147338 : Forces 13 101 11 [1,5,10,0,8,7,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step387528 : Forces 13 101 14 [1,5,0,10,8,7,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387529 : Forces 13 101 14 [1,5,13,10,8,7,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step448285 : Forces 13 101 17 [1,5,0,10,8,7,13,4,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448286 : Forces 13 101 17 [1,5,16,10,8,7,13,4,0,3,9,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step448287 : Forces 13 101 17 [1,5,0,10,8,7,13,4,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441364 : Forces 13 101 16 [1,5,0,10,8,7,13,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step448285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424324 : Forces 13 101 15 [1,5,0,10,8,7,13,4,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441364
  decide +kernel

theorem step387530 : Forces 13 101 14 [1,5,0,10,8,7,13,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424324
  decide +kernel

theorem step387531 : Forces 13 101 14 [1,5,0,10,8,7,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318550 : Forces 13 101 13 [1,5,0,10,8,7,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387530⟩, True.intro⟩, step387531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225380 : Forces 13 101 12 [1,5,0,10,8,7,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318550
  decide +kernel

theorem step147339 : Forces 13 101 11 [1,5,0,10,8,7,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225380
  decide +kernel

theorem step147340 : Forces 13 101 11 [1,5,0,0,8,7,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147341 : Forces 13 101 11 [1,5,0,0,8,7,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86065 : Forces 13 101 10 [1,5,0,0,8,7,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147338⟩, step147339⟩, True.intro⟩, True.intro⟩, step147340⟩, True.intro⟩, step147341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41630 : Forces 13 101 9 [1,5,0,0,8,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86061⟩, step86062⟩, True.intro⟩, True.intro⟩, step86063⟩, True.intro⟩, step86064⟩, True.intro⟩, step86065⟩, True.intro⟩
  decide +kernel

theorem step86066 : Forces 13 101 10 [1,5,0,0,0,7,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step86067 : Forces 13 101 10 [1,5,9,0,0,7,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147342 : Forces 13 101 11 [1,5,0,9,0,7,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147343 : Forces 13 101 11 [1,5,10,9,0,7,8,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step147344 : Forces 13 101 11 [1,5,0,9,10,7,8,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step147345 : Forces 13 101 11 [1,5,0,9,0,7,8,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step147346 : Forces 13 101 11 [1,5,0,9,0,7,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86068 : Forces 13 101 10 [1,5,0,9,0,7,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147343⟩, True.intro⟩, step147344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147345⟩, True.intro⟩, step147346⟩, True.intro⟩
  decide +kernel

theorem step86069 : Forces 13 101 10 [1,5,0,0,9,7,8,4,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step86070 : Forces 13 101 10 [1,5,0,0,0,7,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86071 : Forces 13 101 10 [1,5,0,0,0,7,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41631 : Forces 13 101 9 [1,5,0,0,0,7,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86067⟩, step86068⟩, step86069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86070⟩, True.intro⟩, step86071⟩, True.intro⟩
  decide +kernel

theorem step41632 : Forces 13 101 9 [1,5,0,0,0,7,0,4,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step86072 : Forces 13 101 10 [1,5,0,0,0,7,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step86073 : Forces 13 101 10 [1,5,9,0,0,7,0,4,0,3,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a68841842082102),(1667,p 0x2a4a504473986922106),(1667,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step318551 : Forces 13 101 13 [1,5,0,9,0,7,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318552 : Forces 13 101 13 [1,5,12,9,0,7,0,4,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step424325 : Forces 13 101 15 [1,5,0,9,12,7,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424326 : Forces 13 101 15 [1,5,14,9,12,7,0,4,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step424327 : Forces 13 101 15 [1,5,0,9,12,7,14,4,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step424328 : Forces 13 101 15 [1,5,0,9,12,7,0,4,14,3,8,2] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step387532 : Forces 13 101 14 [1,5,0,9,12,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424327⟩, True.intro⟩, step424328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318553 : Forces 13 101 13 [1,5,0,9,12,7,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387532
  decide +kernel

theorem step424329 : Forces 13 101 15 [1,5,0,9,0,7,12,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424330 : Forces 13 101 15 [1,5,14,9,0,7,12,4,0,3,8,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step424331 : Forces 13 101 15 [1,5,0,9,14,7,12,4,0,3,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step424332 : Forces 13 101 15 [1,5,0,9,0,7,12,4,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step387533 : Forces 13 101 14 [1,5,0,9,0,7,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424330⟩, True.intro⟩, step424331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318554 : Forces 13 101 13 [1,5,0,9,0,7,12,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387533
  decide +kernel

theorem step318555 : Forces 13 101 13 [1,5,0,9,0,7,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225381 : Forces 13 101 12 [1,5,0,9,0,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318552⟩, True.intro⟩, step318553⟩, True.intro⟩, step318554⟩, True.intro⟩, step318555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147347 : Forces 13 101 11 [1,5,0,9,0,7,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225381
  decide +kernel

theorem step86074 : Forces 13 101 10 [1,5,0,9,0,7,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147347
  decide +kernel

theorem step318556 : Forces 13 101 13 [1,5,0,0,9,7,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424333 : Forces 13 101 15 [1,5,12,0,9,7,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step441365 : Forces 13 101 16 [1,5,12,14,9,7,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441366 : Forces 13 101 16 [1,5,12,14,9,7,15,4,0,3,8,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step441367 : Forces 13 101 16 [1,5,12,14,9,7,0,4,15,3,8,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step424334 : Forces 13 101 15 [1,5,12,14,9,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441366⟩, True.intro⟩, step441367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424335 : Forces 13 101 15 [1,5,12,0,9,7,14,4,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step424336 : Forces 13 101 15 [1,5,12,0,9,7,0,4,14,3,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387534 : Forces 13 101 14 [1,5,12,0,9,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424334⟩, True.intro⟩, True.intro⟩, step424335⟩, True.intro⟩, step424336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318557 : Forces 13 101 13 [1,5,12,0,9,7,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387534
  decide +kernel

theorem step424337 : Forces 13 101 15 [1,5,0,12,9,7,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441368 : Forces 13 101 16 [1,5,14,12,9,7,0,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441369 : Forces 13 101 16 [1,5,14,12,9,7,15,4,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441370 : Forces 13 101 16 [1,5,14,12,9,7,0,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424338 : Forces 13 101 15 [1,5,14,12,9,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441369⟩, True.intro⟩, step441370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424339 : Forces 13 101 15 [1,5,0,12,9,7,14,4,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step424340 : Forces 13 101 15 [1,5,0,12,9,7,0,4,14,3,8,2] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step387535 : Forces 13 101 14 [1,5,0,12,9,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424339⟩, True.intro⟩, step424340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318558 : Forces 13 101 13 [1,5,0,12,9,7,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387535
  decide +kernel

theorem step318559 : Forces 13 101 13 [1,5,0,0,9,7,12,4,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step318560 : Forces 13 101 13 [1,5,0,0,9,7,0,4,12,3,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step225382 : Forces 13 101 12 [1,5,0,0,9,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318557⟩, step318558⟩, True.intro⟩, True.intro⟩, step318559⟩, True.intro⟩, step318560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147348 : Forces 13 101 11 [1,5,0,0,9,7,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225382
  decide +kernel

theorem step86075 : Forces 13 101 10 [1,5,0,0,9,7,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147348
  decide +kernel

theorem step86076 : Forces 13 101 10 [1,5,0,0,0,7,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86077 : Forces 13 101 10 [1,5,0,0,0,7,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41633 : Forces 13 101 9 [1,5,0,0,0,7,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86073⟩, step86074⟩, step86075⟩, True.intro⟩, step86076⟩, True.intro⟩, step86077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18881 : Forces 13 101 8 [1,5,0,0,0,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41628⟩, step41629⟩, step41630⟩, True.intro⟩, step41631⟩, True.intro⟩, step41632⟩, True.intro⟩, step41633⟩, True.intro⟩
  decide +kernel

end Pure13L101
