import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39564 : Forces 13 101 9 [1,5,0,7,0,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step39565 : Forces 13 101 9 [1,5,8,7,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step82476 : Forces 13 101 10 [1,5,0,7,8,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step82477 : Forces 13 101 10 [1,5,9,7,8,0,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step82478 : Forces 13 101 10 [1,5,0,7,8,9,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82479 : Forces 13 101 10 [1,5,0,7,8,0,9,3,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step82480 : Forces 13 101 10 [1,5,0,7,8,0,0,3,9,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4134c831439882c518828c2)] ?_
  decide +kernel

theorem step82481 : Forces 13 101 10 [1,5,0,7,8,0,0,3,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step39566 : Forces 13 101 9 [1,5,0,7,8,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82477⟩, True.intro⟩, True.intro⟩, step82478⟩, step82479⟩, True.intro⟩, step82480⟩, True.intro⟩, step82481⟩, True.intro⟩
  decide +kernel

theorem step82482 : Forces 13 101 10 [1,5,0,7,0,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82483 : Forces 13 101 10 [1,5,9,7,0,8,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143290 : Forces 13 101 11 [1,5,0,7,9,8,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143291 : Forces 13 101 11 [1,5,10,7,9,8,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step143292 : Forces 13 101 11 [1,5,0,7,9,8,10,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143293 : Forces 13 101 11 [1,5,0,7,9,8,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step143294 : Forces 13 101 11 [1,5,0,7,9,8,0,3,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step82484 : Forces 13 101 10 [1,5,0,7,9,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143292⟩, True.intro⟩, step143293⟩, True.intro⟩, step143294⟩, True.intro⟩
  decide +kernel

theorem step143295 : Forces 13 101 11 [1,5,0,7,0,8,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143296 : Forces 13 101 11 [1,5,10,7,0,8,9,3,0,4,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step143297 : Forces 13 101 11 [1,5,0,7,10,8,9,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step143298 : Forces 13 101 11 [1,5,0,7,0,8,9,3,10,4,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step143299 : Forces 13 101 11 [1,5,0,7,0,8,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82485 : Forces 13 101 10 [1,5,0,7,0,8,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143296⟩, True.intro⟩, step143297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143298⟩, True.intro⟩, step143299⟩, True.intro⟩
  decide +kernel

theorem step82486 : Forces 13 101 10 [1,5,0,7,0,8,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143300 : Forces 13 101 11 [1,5,0,7,0,8,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143301 : Forces 13 101 11 [1,5,10,7,0,8,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step314551 : Forces 13 101 13 [1,5,0,7,10,8,0,3,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314552 : Forces 13 101 13 [1,5,12,7,10,8,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step314553 : Forces 13 101 13 [1,5,0,7,10,8,12,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314554 : Forces 13 101 13 [1,5,0,7,10,8,0,3,12,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221251 : Forces 13 101 12 [1,5,0,7,10,8,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step314551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314553⟩, True.intro⟩, step314554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143302 : Forces 13 101 11 [1,5,0,7,10,8,0,3,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step221251
  decide +kernel

theorem step143303 : Forces 13 101 11 [1,5,0,7,0,8,10,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143304 : Forces 13 101 11 [1,5,0,7,0,8,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82487 : Forces 13 101 10 [1,5,0,7,0,8,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143301⟩, True.intro⟩, step143302⟩, True.intro⟩, step143303⟩, True.intro⟩, step143304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39567 : Forces 13 101 9 [1,5,0,7,0,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82483⟩, True.intro⟩, step82484⟩, True.intro⟩, step82485⟩, True.intro⟩, step82486⟩, True.intro⟩, step82487⟩, True.intro⟩
  decide +kernel

theorem step82488 : Forces 13 101 10 [1,5,0,7,0,0,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step82489 : Forces 13 101 10 [1,5,9,7,0,0,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(179,p 0x3262d454a4a0524e45118a40a51852882942),(1428,p 0xc98b51529281293913452902946),(893,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step82490 : Forces 13 101 10 [1,5,0,7,9,0,8,3,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0xc98b50631818c6)] ?_
  decide +kernel

theorem step143305 : Forces 13 101 11 [1,5,0,7,0,9,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143306 : Forces 13 101 11 [1,5,10,7,0,9,8,3,0,4,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step143307 : Forces 13 101 11 [1,5,0,7,10,9,8,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step143308 : Forces 13 101 11 [1,5,0,7,0,9,8,3,10,4,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step384969 : Forces 13 101 14 [1,5,0,7,0,9,8,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384970 : Forces 13 101 14 [1,5,13,7,0,9,8,3,0,4,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step384971 : Forces 13 101 14 [1,5,0,7,13,9,8,3,0,4,10,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384972 : Forces 13 101 14 [1,5,0,7,0,9,8,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314555 : Forces 13 101 13 [1,5,0,7,0,9,8,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step384969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384970⟩, True.intro⟩, step384971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221252 : Forces 13 101 12 [1,5,0,7,0,9,8,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314555
  decide +kernel

theorem step143309 : Forces 13 101 11 [1,5,0,7,0,9,8,3,0,4,10,2] [] Required := by
  refine advance 6 8 ?_ step221252
  decide +kernel

theorem step82491 : Forces 13 101 10 [1,5,0,7,0,9,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143306⟩, True.intro⟩, step143307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143308⟩, True.intro⟩, step143309⟩, True.intro⟩
  decide +kernel

theorem step82492 : Forces 13 101 10 [1,5,0,7,0,0,8,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step82493 : Forces 13 101 10 [1,5,0,7,0,0,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39568 : Forces 13 101 9 [1,5,0,7,0,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82489⟩, True.intro⟩, step82490⟩, step82491⟩, True.intro⟩, True.intro⟩, step82492⟩, True.intro⟩, step82493⟩, True.intro⟩
  decide +kernel

theorem step39569 : Forces 13 101 9 [1,5,0,7,0,0,0,3,8,4,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step82494 : Forces 13 101 10 [1,5,0,7,0,0,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step82495 : Forces 13 101 10 [1,5,9,7,0,0,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step221253 : Forces 13 101 12 [1,5,0,7,9,0,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step221254 : Forces 13 101 12 [1,5,11,7,9,0,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step384973 : Forces 13 101 14 [1,5,0,7,9,11,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step384974 : Forces 13 101 14 [1,5,13,7,9,11,0,3,0,4,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step384975 : Forces 13 101 14 [1,5,0,7,9,11,13,3,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step384976 : Forces 13 101 14 [1,5,0,7,9,11,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314556 : Forces 13 101 13 [1,5,0,7,9,11,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384975⟩, True.intro⟩, step384976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221255 : Forces 13 101 12 [1,5,0,7,9,11,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314556
  decide +kernel

theorem step221256 : Forces 13 101 12 [1,5,0,7,9,0,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221257 : Forces 13 101 12 [1,5,0,7,9,0,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143310 : Forces 13 101 11 [1,5,0,7,9,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221254⟩, True.intro⟩, True.intro⟩, step221255⟩, step221256⟩, True.intro⟩, step221257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82496 : Forces 13 101 10 [1,5,0,7,9,0,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143310
  decide +kernel

theorem step221258 : Forces 13 101 12 [1,5,0,7,0,9,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221259 : Forces 13 101 12 [1,5,11,7,0,9,0,3,0,4,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step384977 : Forces 13 101 14 [1,5,0,7,11,9,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step384978 : Forces 13 101 14 [1,5,13,7,11,9,0,3,0,4,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step440391 : Forces 13 101 16 [1,5,0,7,11,9,13,3,0,4,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440392 : Forces 13 101 16 [1,5,15,7,11,9,13,3,0,4,8,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step440393 : Forces 13 101 16 [1,5,0,7,11,9,13,3,15,4,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step422540 : Forces 13 101 15 [1,5,0,7,11,9,13,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step440391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384979 : Forces 13 101 14 [1,5,0,7,11,9,13,3,0,4,8,2] [] Required := by
  refine advance 9 12 ?_ step422540
  decide +kernel

theorem step384980 : Forces 13 101 14 [1,5,0,7,11,9,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314557 : Forces 13 101 13 [1,5,0,7,11,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384979⟩, True.intro⟩, step384980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221260 : Forces 13 101 12 [1,5,0,7,11,9,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314557
  decide +kernel

theorem step221261 : Forces 13 101 12 [1,5,0,7,0,9,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221262 : Forces 13 101 12 [1,5,0,7,0,9,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143311 : Forces 13 101 11 [1,5,0,7,0,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221259⟩, True.intro⟩, step221260⟩, True.intro⟩, step221261⟩, True.intro⟩, step221262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82497 : Forces 13 101 10 [1,5,0,7,0,9,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143311
  decide +kernel

theorem step82498 : Forces 13 101 10 [1,5,0,7,0,0,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82499 : Forces 13 101 10 [1,5,0,7,0,0,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39570 : Forces 13 101 9 [1,5,0,7,0,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82495⟩, True.intro⟩, step82496⟩, step82497⟩, step82498⟩, True.intro⟩, step82499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17818 : Forces 13 101 8 [1,5,0,7,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39565⟩, True.intro⟩, step39566⟩, step39567⟩, step39568⟩, True.intro⟩, step39569⟩, True.intro⟩, step39570⟩, True.intro⟩
  decide +kernel

theorem step39571 : Forces 13 101 9 [1,5,0,0,7,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82500 : Forces 13 101 10 [1,5,8,0,7,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82501 : Forces 13 101 10 [1,5,8,9,7,0,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step143312 : Forces 13 101 11 [1,5,8,0,7,9,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143313 : Forces 13 101 11 [1,5,8,10,7,9,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143314 : Forces 13 101 11 [1,5,8,0,7,9,10,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143315 : Forces 13 101 11 [1,5,8,0,7,9,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step143316 : Forces 13 101 11 [1,5,8,0,7,9,0,3,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step82502 : Forces 13 101 10 [1,5,8,0,7,9,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143313⟩, True.intro⟩, True.intro⟩, step143314⟩, True.intro⟩, step143315⟩, True.intro⟩, step143316⟩, True.intro⟩
  decide +kernel

theorem step143317 : Forces 13 101 11 [1,5,8,0,7,0,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143318 : Forces 13 101 11 [1,5,8,10,7,0,9,3,0,4,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step221263 : Forces 13 101 12 [1,5,8,0,7,10,9,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step221264 : Forces 13 101 12 [1,5,8,11,7,10,9,3,0,4,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step221265 : Forces 13 101 12 [1,5,8,0,7,10,9,3,11,4,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step221266 : Forces 13 101 12 [1,5,8,0,7,10,9,3,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step143319 : Forces 13 101 11 [1,5,8,0,7,10,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221265⟩, True.intro⟩, step221266⟩, True.intro⟩
  decide +kernel

theorem step143320 : Forces 13 101 11 [1,5,8,0,7,0,9,3,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step143321 : Forces 13 101 11 [1,5,8,0,7,0,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82503 : Forces 13 101 10 [1,5,8,0,7,0,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143318⟩, True.intro⟩, step143319⟩, True.intro⟩, True.intro⟩, step143320⟩, True.intro⟩, step143321⟩, True.intro⟩
  decide +kernel

theorem step82504 : Forces 13 101 10 [1,5,8,0,7,0,0,3,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step82505 : Forces 13 101 10 [1,5,8,0,7,0,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step39572 : Forces 13 101 9 [1,5,8,0,7,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82501⟩, True.intro⟩, step82502⟩, step82503⟩, True.intro⟩, step82504⟩, True.intro⟩, step82505⟩, True.intro⟩
  decide +kernel

theorem step82506 : Forces 13 101 10 [1,5,0,8,7,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step82507 : Forces 13 101 10 [1,5,9,8,7,0,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step82508 : Forces 13 101 10 [1,5,0,8,7,9,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82509 : Forces 13 101 10 [1,5,0,8,7,0,9,3,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0xc98b50631818c6)] ?_
  decide +kernel

theorem step82510 : Forces 13 101 10 [1,5,0,8,7,0,0,3,9,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316918b4134c831439882c518828c2),(834,p 0x64c5a889e318a1c318818c2)] ?_
  decide +kernel

theorem step82511 : Forces 13 101 10 [1,5,0,8,7,0,0,3,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step39573 : Forces 13 101 9 [1,5,0,8,7,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82507⟩, True.intro⟩, True.intro⟩, step82508⟩, step82509⟩, True.intro⟩, step82510⟩, True.intro⟩, step82511⟩, True.intro⟩
  decide +kernel

theorem step82512 : Forces 13 101 10 [1,5,0,0,7,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step82513 : Forces 13 101 10 [1,5,9,0,7,8,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step143322 : Forces 13 101 11 [1,5,0,9,7,8,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143323 : Forces 13 101 11 [1,5,10,9,7,8,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143324 : Forces 13 101 11 [1,5,0,9,7,8,10,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143325 : Forces 13 101 11 [1,5,0,9,7,8,0,3,10,4,0,2] [] Required := by
  refine priced 10001 [(143,p 0x19316a18b48c5a0c94730a39441c834518828c2),(857,p 0xc98b50c5a462d054939841ca34518828c2)] ?_
  decide +kernel

theorem step143326 : Forces 13 101 11 [1,5,0,9,7,8,0,3,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step82514 : Forces 13 101 10 [1,5,0,9,7,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143324⟩, True.intro⟩, step143325⟩, True.intro⟩, step143326⟩, True.intro⟩
  decide +kernel

theorem step82515 : Forces 13 101 10 [1,5,0,0,7,8,9,3,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step82516 : Forces 13 101 10 [1,5,0,0,7,8,0,3,9,4,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step82517 : Forces 13 101 10 [1,5,0,0,7,8,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step39574 : Forces 13 101 9 [1,5,0,0,7,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82513⟩, step82514⟩, True.intro⟩, True.intro⟩, step82515⟩, True.intro⟩, step82516⟩, True.intro⟩, step82517⟩, True.intro⟩
  decide +kernel

theorem step82518 : Forces 13 101 10 [1,5,0,0,7,0,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step143327 : Forces 13 101 11 [1,5,9,0,7,0,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143328 : Forces 13 101 11 [1,5,9,10,7,0,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step143329 : Forces 13 101 11 [1,5,9,0,7,10,8,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143330 : Forces 13 101 11 [1,5,9,0,7,0,8,3,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step143331 : Forces 13 101 11 [1,5,9,0,7,0,8,3,0,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step82519 : Forces 13 101 10 [1,5,9,0,7,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143328⟩, True.intro⟩, step143329⟩, True.intro⟩, True.intro⟩, step143330⟩, True.intro⟩, step143331⟩, True.intro⟩
  decide +kernel

theorem step82520 : Forces 13 101 10 [1,5,0,9,7,0,8,3,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0xc98b50631818c6)] ?_
  decide +kernel

theorem step82521 : Forces 13 101 10 [1,5,0,0,7,9,8,3,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step82522 : Forces 13 101 10 [1,5,0,0,7,0,8,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step82523 : Forces 13 101 10 [1,5,0,0,7,0,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39575 : Forces 13 101 9 [1,5,0,0,7,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82519⟩, step82520⟩, True.intro⟩, step82521⟩, True.intro⟩, True.intro⟩, step82522⟩, True.intro⟩, step82523⟩, True.intro⟩
  decide +kernel

theorem step39576 : Forces 13 101 9 [1,5,0,0,7,0,0,3,8,4,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step82524 : Forces 13 101 10 [1,5,0,0,7,0,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82525 : Forces 13 101 10 [1,5,9,0,7,0,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step221267 : Forces 13 101 12 [1,5,0,9,7,0,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step221268 : Forces 13 101 12 [1,5,11,9,7,0,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step384981 : Forces 13 101 14 [1,5,0,9,7,11,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step384982 : Forces 13 101 14 [1,5,13,9,7,11,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step384983 : Forces 13 101 14 [1,5,0,9,7,11,13,3,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step384984 : Forces 13 101 14 [1,5,0,9,7,11,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314558 : Forces 13 101 13 [1,5,0,9,7,11,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384983⟩, True.intro⟩, step384984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221269 : Forces 13 101 12 [1,5,0,9,7,11,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314558
  decide +kernel

theorem step221270 : Forces 13 101 12 [1,5,0,9,7,0,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221271 : Forces 13 101 12 [1,5,0,9,7,0,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143332 : Forces 13 101 11 [1,5,0,9,7,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221268⟩, True.intro⟩, True.intro⟩, step221269⟩, step221270⟩, True.intro⟩, step221271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82526 : Forces 13 101 10 [1,5,0,9,7,0,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143332
  decide +kernel

theorem step221272 : Forces 13 101 12 [1,5,0,0,7,9,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221273 : Forces 13 101 12 [1,5,11,0,7,9,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step384985 : Forces 13 101 14 [1,5,0,11,7,9,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step384986 : Forces 13 101 14 [1,5,13,11,7,9,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step384987 : Forces 13 101 14 [1,5,0,11,7,9,13,3,0,4,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step384988 : Forces 13 101 14 [1,5,0,11,7,9,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314559 : Forces 13 101 13 [1,5,0,11,7,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384987⟩, True.intro⟩, step384988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221274 : Forces 13 101 12 [1,5,0,11,7,9,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314559
  decide +kernel

theorem step221275 : Forces 13 101 12 [1,5,0,0,7,9,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221276 : Forces 13 101 12 [1,5,0,0,7,9,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143333 : Forces 13 101 11 [1,5,0,0,7,9,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221273⟩, step221274⟩, True.intro⟩, True.intro⟩, step221275⟩, True.intro⟩, step221276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82527 : Forces 13 101 10 [1,5,0,0,7,9,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143333
  decide +kernel

theorem step82528 : Forces 13 101 10 [1,5,0,0,7,0,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82529 : Forces 13 101 10 [1,5,0,0,7,0,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39577 : Forces 13 101 9 [1,5,0,0,7,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82525⟩, step82526⟩, True.intro⟩, step82527⟩, step82528⟩, True.intro⟩, step82529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17819 : Forces 13 101 8 [1,5,0,0,7,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39572⟩, step39573⟩, True.intro⟩, step39574⟩, step39575⟩, True.intro⟩, step39576⟩, True.intro⟩, step39577⟩, True.intro⟩
  decide +kernel

theorem step39578 : Forces 13 101 9 [1,5,0,0,0,7,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82530 : Forces 13 101 10 [1,5,8,0,0,7,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82531 : Forces 13 101 10 [1,5,8,9,0,7,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143334 : Forces 13 101 11 [1,5,8,0,9,7,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143335 : Forces 13 101 11 [1,5,8,10,9,7,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143336 : Forces 13 101 11 [1,5,8,0,9,7,10,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143337 : Forces 13 101 11 [1,5,8,0,9,7,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step143338 : Forces 13 101 11 [1,5,8,0,9,7,0,3,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step82532 : Forces 13 101 10 [1,5,8,0,9,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143335⟩, True.intro⟩, True.intro⟩, step143336⟩, True.intro⟩, step143337⟩, True.intro⟩, step143338⟩, True.intro⟩
  decide +kernel

theorem step82533 : Forces 13 101 10 [1,5,8,0,0,7,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step82534 : Forces 13 101 10 [1,5,8,0,0,7,0,3,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step82535 : Forces 13 101 10 [1,5,8,0,0,7,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step39579 : Forces 13 101 9 [1,5,8,0,0,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82531⟩, step82532⟩, True.intro⟩, step82533⟩, True.intro⟩, step82534⟩, True.intro⟩, step82535⟩, True.intro⟩
  decide +kernel

theorem step82536 : Forces 13 101 10 [1,5,0,8,0,7,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82537 : Forces 13 101 10 [1,5,9,8,0,7,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143339 : Forces 13 101 11 [1,5,0,8,9,7,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143340 : Forces 13 101 11 [1,5,10,8,9,7,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143341 : Forces 13 101 11 [1,5,0,8,9,7,10,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step143342 : Forces 13 101 11 [1,5,0,8,9,7,0,3,10,4,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step143343 : Forces 13 101 11 [1,5,0,8,9,7,0,3,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step82538 : Forces 13 101 10 [1,5,0,8,9,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143341⟩, True.intro⟩, step143342⟩, True.intro⟩, step143343⟩, True.intro⟩
  decide +kernel

theorem step143344 : Forces 13 101 11 [1,5,0,8,0,7,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143345 : Forces 13 101 11 [1,5,10,8,0,7,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143346 : Forces 13 101 11 [1,5,0,8,10,7,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143347 : Forces 13 101 11 [1,5,0,8,0,7,9,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step143348 : Forces 13 101 11 [1,5,0,8,0,7,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82539 : Forces 13 101 10 [1,5,0,8,0,7,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143345⟩, True.intro⟩, step143346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143347⟩, True.intro⟩, step143348⟩, True.intro⟩
  decide +kernel

theorem step82540 : Forces 13 101 10 [1,5,0,8,0,7,0,3,9,4,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143349 : Forces 13 101 11 [1,5,0,8,0,7,0,3,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143350 : Forces 13 101 11 [1,5,10,8,0,7,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step314560 : Forces 13 101 13 [1,5,0,8,10,7,0,3,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314561 : Forces 13 101 13 [1,5,12,8,10,7,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step314562 : Forces 13 101 13 [1,5,0,8,10,7,12,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314563 : Forces 13 101 13 [1,5,0,8,10,7,0,3,12,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221277 : Forces 13 101 12 [1,5,0,8,10,7,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step314560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314562⟩, True.intro⟩, step314563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143351 : Forces 13 101 11 [1,5,0,8,10,7,0,3,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step221277
  decide +kernel

theorem step143352 : Forces 13 101 11 [1,5,0,8,0,7,10,3,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143353 : Forces 13 101 11 [1,5,0,8,0,7,0,3,10,4,9,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82541 : Forces 13 101 10 [1,5,0,8,0,7,0,3,0,4,9,2] [] Required := by
  refine splitGap ?_ step143349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143350⟩, True.intro⟩, step143351⟩, True.intro⟩, step143352⟩, True.intro⟩, step143353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39580 : Forces 13 101 9 [1,5,0,8,0,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82537⟩, True.intro⟩, step82538⟩, True.intro⟩, step82539⟩, True.intro⟩, step82540⟩, True.intro⟩, step82541⟩, True.intro⟩
  decide +kernel

theorem step82542 : Forces 13 101 10 [1,5,0,0,8,7,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step82543 : Forces 13 101 10 [1,5,9,0,8,7,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step143354 : Forces 13 101 11 [1,5,0,9,8,7,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143355 : Forces 13 101 11 [1,5,10,9,8,7,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143356 : Forces 13 101 11 [1,5,0,9,8,7,10,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step143357 : Forces 13 101 11 [1,5,0,9,8,7,0,3,10,4,0,2] [] Required := by
  refine collision 3 5 7 10 17 ?_
  decide +kernel

theorem step221278 : Forces 13 101 12 [1,5,0,9,8,7,0,3,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221279 : Forces 13 101 12 [1,5,11,9,8,7,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step221280 : Forces 13 101 12 [1,5,0,9,8,7,11,3,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step221281 : Forces 13 101 12 [1,5,0,9,8,7,0,3,11,4,10,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143358 : Forces 13 101 11 [1,5,0,9,8,7,0,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step221278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221280⟩, True.intro⟩, step221281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82544 : Forces 13 101 10 [1,5,0,9,8,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143356⟩, True.intro⟩, step143357⟩, True.intro⟩, step143358⟩, True.intro⟩
  decide +kernel

theorem step82545 : Forces 13 101 10 [1,5,0,0,8,7,9,3,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step82546 : Forces 13 101 10 [1,5,0,0,8,7,0,3,9,4,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step82547 : Forces 13 101 10 [1,5,0,0,8,7,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step39581 : Forces 13 101 9 [1,5,0,0,8,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82543⟩, step82544⟩, True.intro⟩, True.intro⟩, step82545⟩, True.intro⟩, step82546⟩, True.intro⟩, step82547⟩, True.intro⟩
  decide +kernel

theorem step82548 : Forces 13 101 10 [1,5,0,0,0,7,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step82549 : Forces 13 101 10 [1,5,9,0,0,7,8,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step143359 : Forces 13 101 11 [1,5,0,9,0,7,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143360 : Forces 13 101 11 [1,5,10,9,0,7,8,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143361 : Forces 13 101 11 [1,5,0,9,10,7,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step143362 : Forces 13 101 11 [1,5,0,9,0,7,8,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step384989 : Forces 13 101 14 [1,5,0,9,0,7,8,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384990 : Forces 13 101 14 [1,5,13,9,0,7,8,3,0,4,10,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step450114 : Forces 13 101 18 [1,5,0,9,13,7,8,3,0,4,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450115 : Forces 13 101 18 [1,5,17,9,13,7,8,3,0,4,10,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step450116 : Forces 13 101 18 [1,5,0,9,13,7,8,3,17,4,10,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step447766 : Forces 13 101 17 [1,5,0,9,13,7,8,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step450114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440394 : Forces 13 101 16 [1,5,0,9,13,7,8,3,0,4,10,2] [] Required := by
  refine advance 9 12 ?_ step447766
  decide +kernel

theorem step422541 : Forces 13 101 15 [1,5,0,9,13,7,8,3,0,4,10,2] [] Required := by
  refine advance 5 7 ?_ step440394
  decide +kernel

theorem step384991 : Forces 13 101 14 [1,5,0,9,13,7,8,3,0,4,10,2] [] Required := by
  refine advance 9 11 ?_ step422541
  decide +kernel

theorem step384992 : Forces 13 101 14 [1,5,0,9,0,7,8,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314564 : Forces 13 101 13 [1,5,0,9,0,7,8,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step384989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384990⟩, True.intro⟩, step384991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221282 : Forces 13 101 12 [1,5,0,9,0,7,8,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314564
  decide +kernel

theorem step143363 : Forces 13 101 11 [1,5,0,9,0,7,8,3,0,4,10,2] [] Required := by
  refine advance 6 8 ?_ step221282
  decide +kernel

theorem step82550 : Forces 13 101 10 [1,5,0,9,0,7,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143360⟩, True.intro⟩, step143361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143362⟩, True.intro⟩, step143363⟩, True.intro⟩
  decide +kernel

theorem step82551 : Forces 13 101 10 [1,5,0,0,9,7,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82552 : Forces 13 101 10 [1,5,0,0,0,7,8,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step82553 : Forces 13 101 10 [1,5,0,0,0,7,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39582 : Forces 13 101 9 [1,5,0,0,0,7,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82549⟩, step82550⟩, step82551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82552⟩, True.intro⟩, step82553⟩, True.intro⟩
  decide +kernel

theorem step39583 : Forces 13 101 9 [1,5,0,0,0,7,0,3,8,4,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step82554 : Forces 13 101 10 [1,5,0,0,0,7,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82555 : Forces 13 101 10 [1,5,9,0,0,7,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step221283 : Forces 13 101 12 [1,5,0,9,0,7,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221284 : Forces 13 101 12 [1,5,11,9,0,7,0,3,0,4,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step384993 : Forces 13 101 14 [1,5,0,9,11,7,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step384994 : Forces 13 101 14 [1,5,13,9,11,7,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step384995 : Forces 13 101 14 [1,5,0,9,11,7,13,3,0,4,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384996 : Forces 13 101 14 [1,5,0,9,11,7,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314565 : Forces 13 101 13 [1,5,0,9,11,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384995⟩, True.intro⟩, step384996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221285 : Forces 13 101 12 [1,5,0,9,11,7,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314565
  decide +kernel

theorem step221286 : Forces 13 101 12 [1,5,0,9,0,7,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221287 : Forces 13 101 12 [1,5,0,9,0,7,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143364 : Forces 13 101 11 [1,5,0,9,0,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221284⟩, True.intro⟩, step221285⟩, True.intro⟩, step221286⟩, True.intro⟩, step221287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82556 : Forces 13 101 10 [1,5,0,9,0,7,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143364
  decide +kernel

theorem step221288 : Forces 13 101 12 [1,5,0,0,9,7,0,3,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221289 : Forces 13 101 12 [1,5,11,0,9,7,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step384997 : Forces 13 101 14 [1,5,0,11,9,7,0,3,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440395 : Forces 13 101 16 [1,5,13,11,9,7,0,3,0,4,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440396 : Forces 13 101 16 [1,5,13,11,9,7,15,3,0,4,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step440397 : Forces 13 101 16 [1,5,13,11,9,7,0,3,15,4,8,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step422542 : Forces 13 101 15 [1,5,13,11,9,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step440395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440396⟩, True.intro⟩, step440397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384998 : Forces 13 101 14 [1,5,13,11,9,7,0,3,0,4,8,2] [] Required := by
  refine advance 9 12 ?_ step422542
  decide +kernel

theorem step384999 : Forces 13 101 14 [1,5,0,11,9,7,13,3,0,4,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385000 : Forces 13 101 14 [1,5,0,11,9,7,0,3,13,4,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step314566 : Forces 13 101 13 [1,5,0,11,9,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step384997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384999⟩, True.intro⟩, step385000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221290 : Forces 13 101 12 [1,5,0,11,9,7,0,3,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step314566
  decide +kernel

theorem step221291 : Forces 13 101 12 [1,5,0,0,9,7,11,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221292 : Forces 13 101 12 [1,5,0,0,9,7,0,3,11,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143365 : Forces 13 101 11 [1,5,0,0,9,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step221288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221289⟩, step221290⟩, True.intro⟩, True.intro⟩, step221291⟩, True.intro⟩, step221292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82557 : Forces 13 101 10 [1,5,0,0,9,7,0,3,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step143365
  decide +kernel

theorem step82558 : Forces 13 101 10 [1,5,0,0,0,7,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82559 : Forces 13 101 10 [1,5,0,0,0,7,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39584 : Forces 13 101 9 [1,5,0,0,0,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82555⟩, step82556⟩, step82557⟩, True.intro⟩, step82558⟩, True.intro⟩, step82559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17820 : Forces 13 101 8 [1,5,0,0,0,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39579⟩, step39580⟩, step39581⟩, True.intro⟩, step39582⟩, True.intro⟩, step39583⟩, True.intro⟩, step39584⟩, True.intro⟩
  decide +kernel

end Pure13L101
