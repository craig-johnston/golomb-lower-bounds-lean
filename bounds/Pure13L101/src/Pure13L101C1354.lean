import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38904 : Forces 13 101 9 [1,4,7,0,0,0,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step38905 : Forces 13 101 9 [1,4,7,8,0,0,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step81431 : Forces 13 101 10 [1,4,7,0,8,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81432 : Forces 13 101 10 [1,4,7,9,8,0,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step142115 : Forces 13 101 11 [1,4,7,0,8,9,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142116 : Forces 13 101 11 [1,4,7,10,8,9,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step142117 : Forces 13 101 11 [1,4,7,0,8,9,10,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step142118 : Forces 13 101 11 [1,4,7,0,8,9,0,3,10,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step142119 : Forces 13 101 11 [1,4,7,0,8,9,0,3,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81433 : Forces 13 101 10 [1,4,7,0,8,9,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142116⟩, True.intro⟩, True.intro⟩, step142117⟩, True.intro⟩, step142118⟩, True.intro⟩, step142119⟩, True.intro⟩
  decide +kernel

theorem step81434 : Forces 13 101 10 [1,4,7,0,8,0,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81435 : Forces 13 101 10 [1,4,7,0,8,0,0,3,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81436 : Forces 13 101 10 [1,4,7,0,8,0,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38906 : Forces 13 101 9 [1,4,7,0,8,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81432⟩, True.intro⟩, step81433⟩, step81434⟩, True.intro⟩, step81435⟩, True.intro⟩, step81436⟩, True.intro⟩
  decide +kernel

theorem step81437 : Forces 13 101 10 [1,4,7,0,0,8,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81438 : Forces 13 101 10 [1,4,7,9,0,8,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142120 : Forces 13 101 11 [1,4,7,0,9,8,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142121 : Forces 13 101 11 [1,4,7,10,9,8,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step142122 : Forces 13 101 11 [1,4,7,0,9,8,10,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step142123 : Forces 13 101 11 [1,4,7,0,9,8,0,3,10,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step142124 : Forces 13 101 11 [1,4,7,0,9,8,0,3,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81439 : Forces 13 101 10 [1,4,7,0,9,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142121⟩, True.intro⟩, True.intro⟩, step142122⟩, True.intro⟩, step142123⟩, True.intro⟩, step142124⟩, True.intro⟩
  decide +kernel

theorem step81440 : Forces 13 101 10 [1,4,7,0,0,8,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81441 : Forces 13 101 10 [1,4,7,0,0,8,0,3,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81442 : Forces 13 101 10 [1,4,7,0,0,8,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38907 : Forces 13 101 9 [1,4,7,0,0,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81438⟩, step81439⟩, True.intro⟩, step81440⟩, True.intro⟩, step81441⟩, True.intro⟩, step81442⟩, True.intro⟩
  decide +kernel

theorem step38908 : Forces 13 101 9 [1,4,7,0,0,0,8,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step38909 : Forces 13 101 9 [1,4,7,0,0,0,0,3,8,6,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step38910 : Forces 13 101 9 [1,4,7,0,0,0,0,3,0,6,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x1529282289a58841842082102),(1111,p 0x1525282269a2108),(555,p 0x226962108)] ?_
  decide +kernel

theorem step17451 : Forces 13 101 8 [1,4,7,0,0,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step38904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38905⟩, step38906⟩, step38907⟩, step38908⟩, True.intro⟩, step38909⟩, True.intro⟩, step38910⟩, True.intro⟩
  decide +kernel

theorem step38911 : Forces 13 101 9 [1,4,0,7,0,0,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step38912 : Forces 13 101 9 [1,4,8,7,0,0,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step81443 : Forces 13 101 10 [1,4,0,7,8,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81444 : Forces 13 101 10 [1,4,9,7,8,0,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step81445 : Forces 13 101 10 [1,4,0,7,8,9,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142125 : Forces 13 101 11 [1,4,0,7,8,0,9,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step142126 : Forces 13 101 11 [1,4,10,7,8,0,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step142127 : Forces 13 101 11 [1,4,0,7,8,10,9,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142128 : Forces 13 101 11 [1,4,0,7,8,0,9,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step142129 : Forces 13 101 11 [1,4,0,7,8,0,9,3,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81446 : Forces 13 101 10 [1,4,0,7,8,0,9,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142126⟩, True.intro⟩, True.intro⟩, step142127⟩, True.intro⟩, True.intro⟩, step142128⟩, True.intro⟩, step142129⟩, True.intro⟩
  decide +kernel

theorem step81447 : Forces 13 101 10 [1,4,0,7,8,0,0,3,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step81448 : Forces 13 101 10 [1,4,0,7,8,0,0,3,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step38913 : Forces 13 101 9 [1,4,0,7,8,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81444⟩, True.intro⟩, True.intro⟩, step81445⟩, step81446⟩, True.intro⟩, step81447⟩, True.intro⟩, step81448⟩, True.intro⟩
  decide +kernel

theorem step81449 : Forces 13 101 10 [1,4,0,7,0,8,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81450 : Forces 13 101 10 [1,4,9,7,0,8,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142130 : Forces 13 101 11 [1,4,0,7,9,8,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142131 : Forces 13 101 11 [1,4,10,7,9,8,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step142132 : Forces 13 101 11 [1,4,0,7,9,8,10,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142133 : Forces 13 101 11 [1,4,0,7,9,8,0,3,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step142134 : Forces 13 101 11 [1,4,0,7,9,8,0,3,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81451 : Forces 13 101 10 [1,4,0,7,9,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142132⟩, True.intro⟩, step142133⟩, True.intro⟩, step142134⟩, True.intro⟩
  decide +kernel

theorem step142135 : Forces 13 101 11 [1,4,0,7,0,8,9,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142136 : Forces 13 101 11 [1,4,10,7,0,8,9,3,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step142137 : Forces 13 101 11 [1,4,0,7,10,8,9,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142138 : Forces 13 101 11 [1,4,0,7,0,8,9,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142139 : Forces 13 101 11 [1,4,0,7,0,8,9,3,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81452 : Forces 13 101 10 [1,4,0,7,0,8,9,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142136⟩, True.intro⟩, step142137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142138⟩, True.intro⟩, step142139⟩, True.intro⟩
  decide +kernel

theorem step81453 : Forces 13 101 10 [1,4,0,7,0,8,0,3,9,6,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142140 : Forces 13 101 11 [1,4,0,7,0,8,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142141 : Forces 13 101 11 [1,4,10,7,0,8,0,3,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step142142 : Forces 13 101 11 [1,4,0,7,10,8,0,3,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step313340 : Forces 13 101 13 [1,4,0,7,0,8,10,3,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313341 : Forces 13 101 13 [1,4,12,7,0,8,10,3,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step421946 : Forces 13 101 15 [1,4,0,7,12,8,10,3,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421947 : Forces 13 101 15 [1,4,14,7,12,8,10,3,0,6,9,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step421948 : Forces 13 101 15 [1,4,0,7,12,8,10,3,14,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384009 : Forces 13 101 14 [1,4,0,7,12,8,10,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step421946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313342 : Forces 13 101 13 [1,4,0,7,12,8,10,3,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step384009
  decide +kernel

theorem step313343 : Forces 13 101 13 [1,4,0,7,0,8,10,3,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220119 : Forces 13 101 12 [1,4,0,7,0,8,10,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step313340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313341⟩, True.intro⟩, step313342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142143 : Forces 13 101 11 [1,4,0,7,0,8,10,3,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step220119
  decide +kernel

theorem step142144 : Forces 13 101 11 [1,4,0,7,0,8,0,3,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81454 : Forces 13 101 10 [1,4,0,7,0,8,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step142140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142141⟩, True.intro⟩, step142142⟩, True.intro⟩, step142143⟩, True.intro⟩, step142144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38914 : Forces 13 101 9 [1,4,0,7,0,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81450⟩, True.intro⟩, step81451⟩, True.intro⟩, step81452⟩, True.intro⟩, step81453⟩, True.intro⟩, step81454⟩, True.intro⟩
  decide +kernel

theorem step81455 : Forces 13 101 10 [1,4,0,7,0,0,8,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81456 : Forces 13 101 10 [1,4,9,7,0,0,8,3,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step142145 : Forces 13 101 11 [1,4,0,7,9,0,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step142146 : Forces 13 101 11 [1,4,10,7,9,0,8,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step142147 : Forces 13 101 11 [1,4,0,7,9,10,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142148 : Forces 13 101 11 [1,4,0,7,9,0,8,3,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step142149 : Forces 13 101 11 [1,4,0,7,9,0,8,3,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81457 : Forces 13 101 10 [1,4,0,7,9,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142146⟩, True.intro⟩, True.intro⟩, step142147⟩, True.intro⟩, True.intro⟩, step142148⟩, True.intro⟩, step142149⟩, True.intro⟩
  decide +kernel

theorem step142150 : Forces 13 101 11 [1,4,0,7,0,9,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142151 : Forces 13 101 11 [1,4,10,7,0,9,8,3,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step142152 : Forces 13 101 11 [1,4,0,7,10,9,8,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142153 : Forces 13 101 11 [1,4,0,7,0,9,8,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step384010 : Forces 13 101 14 [1,4,0,7,0,9,8,3,0,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384011 : Forces 13 101 14 [1,4,13,7,0,9,8,3,0,6,10,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step384012 : Forces 13 101 14 [1,4,0,7,13,9,8,3,0,6,10,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384013 : Forces 13 101 14 [1,4,0,7,0,9,8,3,13,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step313344 : Forces 13 101 13 [1,4,0,7,0,9,8,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step384010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384011⟩, True.intro⟩, step384012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220120 : Forces 13 101 12 [1,4,0,7,0,9,8,3,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step313344
  decide +kernel

theorem step142154 : Forces 13 101 11 [1,4,0,7,0,9,8,3,0,6,10,2] [] Required := by
  refine advance 6 8 ?_ step220120
  decide +kernel

theorem step81458 : Forces 13 101 10 [1,4,0,7,0,9,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142151⟩, True.intro⟩, step142152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142153⟩, True.intro⟩, step142154⟩, True.intro⟩
  decide +kernel

theorem step81459 : Forces 13 101 10 [1,4,0,7,0,0,8,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step81460 : Forces 13 101 10 [1,4,0,7,0,0,8,3,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38915 : Forces 13 101 9 [1,4,0,7,0,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81456⟩, True.intro⟩, step81457⟩, step81458⟩, True.intro⟩, True.intro⟩, step81459⟩, True.intro⟩, step81460⟩, True.intro⟩
  decide +kernel

theorem step38916 : Forces 13 101 9 [1,4,0,7,0,0,0,3,8,6,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step81461 : Forces 13 101 10 [1,4,0,7,0,0,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step81462 : Forces 13 101 10 [1,4,9,7,0,0,0,3,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81463 : Forces 13 101 10 [1,4,0,7,9,0,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step220121 : Forces 13 101 12 [1,4,0,7,0,9,0,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220122 : Forces 13 101 12 [1,4,11,7,0,9,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step313345 : Forces 13 101 13 [1,4,0,7,11,9,0,3,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313346 : Forces 13 101 13 [1,4,12,7,11,9,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step384014 : Forces 13 101 14 [1,4,0,7,11,9,12,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384015 : Forces 13 101 14 [1,4,13,7,11,9,12,3,0,6,8,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step384016 : Forces 13 101 14 [1,4,0,7,11,9,12,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313347 : Forces 13 101 13 [1,4,0,7,11,9,12,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313348 : Forces 13 101 13 [1,4,0,7,11,9,0,3,12,6,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step220123 : Forces 13 101 12 [1,4,0,7,11,9,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step313345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313347⟩, True.intro⟩, step313348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220124 : Forces 13 101 12 [1,4,0,7,0,9,11,3,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step220125 : Forces 13 101 12 [1,4,0,7,0,9,0,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step142155 : Forces 13 101 11 [1,4,0,7,0,9,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step220121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220122⟩, True.intro⟩, step220123⟩, True.intro⟩, step220124⟩, True.intro⟩, step220125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81464 : Forces 13 101 10 [1,4,0,7,0,9,0,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step142155
  decide +kernel

theorem step220126 : Forces 13 101 12 [1,4,0,7,0,0,9,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220127 : Forces 13 101 12 [1,4,11,7,0,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step384017 : Forces 13 101 14 [1,4,0,7,11,0,9,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384018 : Forces 13 101 14 [1,4,13,7,11,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step440125 : Forces 13 101 16 [1,4,0,7,11,13,9,3,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440126 : Forces 13 101 16 [1,4,15,7,11,13,9,3,0,6,8,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step440127 : Forces 13 101 16 [1,4,0,7,11,13,9,3,15,6,8,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step421949 : Forces 13 101 15 [1,4,0,7,11,13,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step440125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384019 : Forces 13 101 14 [1,4,0,7,11,13,9,3,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step421949
  decide +kernel

theorem step384020 : Forces 13 101 14 [1,4,0,7,11,0,9,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313349 : Forces 13 101 13 [1,4,0,7,11,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384018⟩, True.intro⟩, True.intro⟩, step384019⟩, True.intro⟩, True.intro⟩, step384020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220128 : Forces 13 101 12 [1,4,0,7,11,0,9,3,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step313349
  decide +kernel

theorem step384021 : Forces 13 101 14 [1,4,0,7,0,11,9,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384022 : Forces 13 101 14 [1,4,13,7,0,11,9,3,0,6,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step384023 : Forces 13 101 14 [1,4,0,7,13,11,9,3,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384024 : Forces 13 101 14 [1,4,0,7,0,11,9,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313350 : Forces 13 101 13 [1,4,0,7,0,11,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384022⟩, True.intro⟩, step384023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220129 : Forces 13 101 12 [1,4,0,7,0,11,9,3,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step313350
  decide +kernel

theorem step220130 : Forces 13 101 12 [1,4,0,7,0,0,9,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step142156 : Forces 13 101 11 [1,4,0,7,0,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step220126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220127⟩, True.intro⟩, step220128⟩, step220129⟩, True.intro⟩, True.intro⟩, step220130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81465 : Forces 13 101 10 [1,4,0,7,0,0,9,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step142156
  decide +kernel

theorem step81466 : Forces 13 101 10 [1,4,0,7,0,0,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step38917 : Forces 13 101 9 [1,4,0,7,0,0,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step81461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81462⟩, True.intro⟩, step81463⟩, step81464⟩, step81465⟩, True.intro⟩, step81466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17452 : Forces 13 101 8 [1,4,0,7,0,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step38911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38912⟩, True.intro⟩, step38913⟩, step38914⟩, step38915⟩, True.intro⟩, step38916⟩, True.intro⟩, step38917⟩, True.intro⟩
  decide +kernel

theorem step38918 : Forces 13 101 9 [1,4,0,0,7,0,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81467 : Forces 13 101 10 [1,4,8,0,7,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81468 : Forces 13 101 10 [1,4,8,9,7,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(411,p 0xc98b51931282a99062863103186),(222,p 0xc98b51931282699062863103186),(126,p 0x64c5a8c9694134483143188),(159,p 0x3262d45ca4a09a2418a),(601,p 0x3262d44c94a08a2318a),(32,p 0xc98b513252822318c),(31,p 0x62d6252922318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step142157 : Forces 13 101 11 [1,4,8,0,7,9,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142158 : Forces 13 101 11 [1,4,8,10,7,9,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142159 : Forces 13 101 11 [1,4,8,0,7,9,10,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142160 : Forces 13 101 11 [1,4,8,0,7,9,0,3,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step142161 : Forces 13 101 11 [1,4,8,0,7,9,0,3,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81469 : Forces 13 101 10 [1,4,8,0,7,9,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142158⟩, True.intro⟩, True.intro⟩, step142159⟩, True.intro⟩, step142160⟩, True.intro⟩, step142161⟩, True.intro⟩
  decide +kernel

theorem step81470 : Forces 13 101 10 [1,4,8,0,7,0,9,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81471 : Forces 13 101 10 [1,4,8,0,7,0,0,3,9,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142162 : Forces 13 101 11 [1,4,8,0,7,0,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step142163 : Forces 13 101 11 [1,4,8,10,7,0,0,3,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step142164 : Forces 13 101 11 [1,4,8,0,7,10,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step142165 : Forces 13 101 11 [1,4,8,0,7,0,10,3,0,6,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142166 : Forces 13 101 11 [1,4,8,0,7,0,0,3,10,6,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step81472 : Forces 13 101 10 [1,4,8,0,7,0,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step142162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142163⟩, True.intro⟩, step142164⟩, step142165⟩, True.intro⟩, step142166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38919 : Forces 13 101 9 [1,4,8,0,7,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81468⟩, True.intro⟩, step81469⟩, step81470⟩, True.intro⟩, step81471⟩, True.intro⟩, step81472⟩, True.intro⟩
  decide +kernel

theorem step81473 : Forces 13 101 10 [1,4,0,8,7,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81474 : Forces 13 101 10 [1,4,9,8,7,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(411,p 0xc98b51931282a99062863103186),(222,p 0xc98b51931282699062863103186),(126,p 0x64c5a8c9694134483143188),(159,p 0x3262d45ca4a09a2418a),(601,p 0x3262d44c94a08a2318a),(32,p 0xc98b513252822318c),(31,p 0x62d6252922318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81475 : Forces 13 101 10 [1,4,0,8,7,9,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142167 : Forces 13 101 11 [1,4,0,8,7,0,9,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step142168 : Forces 13 101 11 [1,4,10,8,7,0,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step142169 : Forces 13 101 11 [1,4,0,8,7,10,9,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142170 : Forces 13 101 11 [1,4,0,8,7,0,9,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step142171 : Forces 13 101 11 [1,4,0,8,7,0,9,3,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81476 : Forces 13 101 10 [1,4,0,8,7,0,9,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142168⟩, True.intro⟩, True.intro⟩, step142169⟩, True.intro⟩, True.intro⟩, step142170⟩, True.intro⟩, step142171⟩, True.intro⟩
  decide +kernel

theorem step81477 : Forces 13 101 10 [1,4,0,8,7,0,0,3,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step81478 : Forces 13 101 10 [1,4,0,8,7,0,0,3,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step38920 : Forces 13 101 9 [1,4,0,8,7,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81474⟩, True.intro⟩, True.intro⟩, step81475⟩, step81476⟩, True.intro⟩, step81477⟩, True.intro⟩, step81478⟩, True.intro⟩
  decide +kernel

theorem step81479 : Forces 13 101 10 [1,4,0,0,7,8,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142172 : Forces 13 101 11 [1,4,9,0,7,8,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142173 : Forces 13 101 11 [1,4,9,10,7,8,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142174 : Forces 13 101 11 [1,4,9,0,7,8,10,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142175 : Forces 13 101 11 [1,4,9,0,7,8,0,3,10,6,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step220131 : Forces 13 101 12 [1,4,9,0,7,8,0,3,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step220132 : Forces 13 101 12 [1,4,9,11,7,8,0,3,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step220133 : Forces 13 101 12 [1,4,9,0,7,8,11,3,0,6,10,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220134 : Forces 13 101 12 [1,4,9,0,7,8,0,3,11,6,10,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step142176 : Forces 13 101 11 [1,4,9,0,7,8,0,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step220131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220132⟩, True.intro⟩, True.intro⟩, step220133⟩, True.intro⟩, step220134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81480 : Forces 13 101 10 [1,4,9,0,7,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142173⟩, True.intro⟩, True.intro⟩, step142174⟩, True.intro⟩, step142175⟩, True.intro⟩, step142176⟩, True.intro⟩
  decide +kernel

theorem step142177 : Forces 13 101 11 [1,4,0,9,7,8,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142178 : Forces 13 101 11 [1,4,10,9,7,8,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step142179 : Forces 13 101 11 [1,4,0,9,7,8,10,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142180 : Forces 13 101 11 [1,4,0,9,7,8,0,3,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step142181 : Forces 13 101 11 [1,4,0,9,7,8,0,3,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81481 : Forces 13 101 10 [1,4,0,9,7,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142179⟩, True.intro⟩, step142180⟩, True.intro⟩, step142181⟩, True.intro⟩
  decide +kernel

theorem step142182 : Forces 13 101 11 [1,4,0,0,7,8,9,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142183 : Forces 13 101 11 [1,4,10,0,7,8,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step142184 : Forces 13 101 11 [1,4,0,10,7,8,9,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142185 : Forces 13 101 11 [1,4,0,0,7,8,9,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step142186 : Forces 13 101 11 [1,4,0,0,7,8,9,3,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81482 : Forces 13 101 10 [1,4,0,0,7,8,9,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142183⟩, step142184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142185⟩, True.intro⟩, step142186⟩, True.intro⟩
  decide +kernel

theorem step81483 : Forces 13 101 10 [1,4,0,0,7,8,0,3,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step81484 : Forces 13 101 10 [1,4,0,0,7,8,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step38921 : Forces 13 101 9 [1,4,0,0,7,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81480⟩, step81481⟩, True.intro⟩, True.intro⟩, step81482⟩, True.intro⟩, step81483⟩, True.intro⟩, step81484⟩, True.intro⟩
  decide +kernel

theorem step81485 : Forces 13 101 10 [1,4,0,0,7,0,8,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step142187 : Forces 13 101 11 [1,4,9,0,7,0,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142188 : Forces 13 101 11 [1,4,9,10,7,0,8,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step142189 : Forces 13 101 11 [1,4,9,0,7,10,8,3,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142190 : Forces 13 101 11 [1,4,9,0,7,0,8,3,10,6,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step142191 : Forces 13 101 11 [1,4,9,0,7,0,8,3,0,6,10,2] [] Required := by
  refine priced 2 [(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step81486 : Forces 13 101 10 [1,4,9,0,7,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142188⟩, True.intro⟩, step142189⟩, True.intro⟩, True.intro⟩, step142190⟩, True.intro⟩, step142191⟩, True.intro⟩
  decide +kernel

theorem step142192 : Forces 13 101 11 [1,4,0,9,7,0,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step142193 : Forces 13 101 11 [1,4,10,9,7,0,8,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step142194 : Forces 13 101 11 [1,4,0,9,7,10,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142195 : Forces 13 101 11 [1,4,0,9,7,0,8,3,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step142196 : Forces 13 101 11 [1,4,0,9,7,0,8,3,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81487 : Forces 13 101 10 [1,4,0,9,7,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142193⟩, True.intro⟩, True.intro⟩, step142194⟩, True.intro⟩, True.intro⟩, step142195⟩, True.intro⟩, step142196⟩, True.intro⟩
  decide +kernel

theorem step142197 : Forces 13 101 11 [1,4,0,0,7,9,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142198 : Forces 13 101 11 [1,4,10,0,7,9,8,3,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142199 : Forces 13 101 11 [1,4,0,10,7,9,8,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142200 : Forces 13 101 11 [1,4,0,0,7,9,8,3,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step142201 : Forces 13 101 11 [1,4,0,0,7,9,8,3,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step81488 : Forces 13 101 10 [1,4,0,0,7,9,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142198⟩, step142199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142200⟩, True.intro⟩, step142201⟩, True.intro⟩
  decide +kernel

theorem step81489 : Forces 13 101 10 [1,4,0,0,7,0,8,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step81490 : Forces 13 101 10 [1,4,0,0,7,0,8,3,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38922 : Forces 13 101 9 [1,4,0,0,7,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81486⟩, step81487⟩, True.intro⟩, step81488⟩, True.intro⟩, True.intro⟩, step81489⟩, True.intro⟩, step81490⟩, True.intro⟩
  decide +kernel

theorem step38923 : Forces 13 101 9 [1,4,0,0,7,0,0,3,8,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step81491 : Forces 13 101 10 [1,4,0,0,7,0,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81492 : Forces 13 101 10 [1,4,9,0,7,0,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step81493 : Forces 13 101 10 [1,4,0,9,7,0,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step81494 : Forces 13 101 10 [1,4,0,0,7,9,0,3,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step220135 : Forces 13 101 12 [1,4,0,0,7,0,9,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220136 : Forces 13 101 12 [1,4,11,0,7,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step384025 : Forces 13 101 14 [1,4,0,11,7,0,9,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384026 : Forces 13 101 14 [1,4,13,11,7,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step440128 : Forces 13 101 16 [1,4,0,11,7,13,9,3,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440129 : Forces 13 101 16 [1,4,15,11,7,13,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step440130 : Forces 13 101 16 [1,4,0,11,7,13,9,3,15,6,8,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step421950 : Forces 13 101 15 [1,4,0,11,7,13,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step440128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384027 : Forces 13 101 14 [1,4,0,11,7,13,9,3,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step421950
  decide +kernel

theorem step384028 : Forces 13 101 14 [1,4,0,11,7,0,9,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313351 : Forces 13 101 13 [1,4,0,11,7,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384026⟩, True.intro⟩, True.intro⟩, step384027⟩, True.intro⟩, True.intro⟩, step384028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220137 : Forces 13 101 12 [1,4,0,11,7,0,9,3,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step313351
  decide +kernel

theorem step384029 : Forces 13 101 14 [1,4,0,0,7,11,9,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step384030 : Forces 13 101 14 [1,4,13,0,7,11,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step384031 : Forces 13 101 14 [1,4,0,13,7,11,9,3,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384032 : Forces 13 101 14 [1,4,0,0,7,11,9,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313352 : Forces 13 101 13 [1,4,0,0,7,11,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384030⟩, step384031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220138 : Forces 13 101 12 [1,4,0,0,7,11,9,3,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step313352
  decide +kernel

theorem step220139 : Forces 13 101 12 [1,4,0,0,7,0,9,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step142202 : Forces 13 101 11 [1,4,0,0,7,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step220135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220136⟩, step220137⟩, True.intro⟩, step220138⟩, True.intro⟩, True.intro⟩, step220139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81495 : Forces 13 101 10 [1,4,0,0,7,0,9,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step142202
  decide +kernel

theorem step81496 : Forces 13 101 10 [1,4,0,0,7,0,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step38924 : Forces 13 101 9 [1,4,0,0,7,0,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step81491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81492⟩, step81493⟩, True.intro⟩, step81494⟩, step81495⟩, True.intro⟩, step81496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17453 : Forces 13 101 8 [1,4,0,0,7,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step38918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38919⟩, step38920⟩, True.intro⟩, step38921⟩, step38922⟩, True.intro⟩, step38923⟩, True.intro⟩, step38924⟩, True.intro⟩
  decide +kernel

end Pure13L101
