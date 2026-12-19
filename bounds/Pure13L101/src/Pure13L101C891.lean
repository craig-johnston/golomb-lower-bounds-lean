import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32707 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step70045 : Forces 13 101 10 [1,3,8,0,0,0,5,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a278a41852082902),(1,p 0x64c5a862d24c941c89e68841842082102),(1,p 0x3262d44c841c79a2908)] ?_
  decide +kernel

theorem step70046 : Forces 13 101 10 [1,3,8,9,0,0,5,0,6,7,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step127351 : Forces 13 101 11 [1,3,8,0,9,0,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127352 : Forces 13 101 11 [1,3,8,10,9,0,5,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step415042 : Forces 13 101 15 [1,3,8,0,9,10,5,0,6,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step415043 : Forces 13 101 15 [1,3,8,14,9,10,5,0,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step415044 : Forces 13 101 15 [1,3,8,0,9,10,5,14,6,7,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step449655 : Forces 13 101 18 [1,3,8,0,9,10,5,0,6,7,14,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step449656 : Forces 13 101 18 [1,3,8,17,9,10,5,0,6,7,14,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step449657 : Forces 13 101 18 [1,3,8,0,9,10,5,17,6,7,14,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step446028 : Forces 13 101 17 [1,3,8,0,9,10,5,0,6,7,14,2] [] Required := by
  refine splitGap ?_ step449655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436751 : Forces 13 101 16 [1,3,8,0,9,10,5,0,6,7,14,2] [] Required := by
  refine advance 10 12 ?_ step446028
  decide +kernel

theorem step415045 : Forces 13 101 15 [1,3,8,0,9,10,5,0,6,7,14,2] [] Required := by
  refine advance 5 7 ?_ step436751
  decide +kernel

theorem step370871 : Forces 13 101 14 [1,3,8,0,9,10,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step415042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415044⟩, True.intro⟩, True.intro⟩, step415045⟩, True.intro⟩
  decide +kernel

theorem step292019 : Forces 13 101 13 [1,3,8,0,9,10,5,0,6,7,0,2] [] Required := by
  refine advance 8 10 ?_ step370871
  decide +kernel

theorem step201473 : Forces 13 101 12 [1,3,8,0,9,10,5,0,6,7,0,2] [] Required := by
  refine advance 0 3 ?_ step292019
  decide +kernel

theorem step127353 : Forces 13 101 11 [1,3,8,0,9,10,5,0,6,7,0,2] [] Required := by
  refine advance 1 3 ?_ step201473
  decide +kernel

theorem step127354 : Forces 13 101 11 [1,3,8,0,9,0,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step127355 : Forces 13 101 11 [1,3,8,0,9,0,5,0,6,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70047 : Forces 13 101 10 [1,3,8,0,9,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step127351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127352⟩, True.intro⟩, step127353⟩, True.intro⟩, step127354⟩, True.intro⟩, True.intro⟩, step127355⟩, True.intro⟩
  decide +kernel

theorem step127356 : Forces 13 101 11 [1,3,8,0,0,9,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step127357 : Forces 13 101 11 [1,3,8,10,0,9,5,0,6,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step436752 : Forces 13 101 16 [1,3,8,0,10,9,5,0,6,7,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step436753 : Forces 13 101 16 [1,3,8,15,10,9,5,0,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step436754 : Forces 13 101 16 [1,3,8,0,10,9,5,15,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a468841842082102)] ?_
  decide +kernel

theorem step436755 : Forces 13 101 16 [1,3,8,0,10,9,5,0,6,7,15,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step415046 : Forces 13 101 15 [1,3,8,0,10,9,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step436752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436754⟩, True.intro⟩, True.intro⟩, step436755⟩, True.intro⟩
  decide +kernel

theorem step370872 : Forces 13 101 14 [1,3,8,0,10,9,5,0,6,7,0,2] [] Required := by
  refine advance 5 7 ?_ step415046
  decide +kernel

theorem step292020 : Forces 13 101 13 [1,3,8,0,10,9,5,0,6,7,0,2] [] Required := by
  refine advance 8 10 ?_ step370872
  decide +kernel

theorem step201474 : Forces 13 101 12 [1,3,8,0,10,9,5,0,6,7,0,2] [] Required := by
  refine advance 0 3 ?_ step292020
  decide +kernel

theorem step127358 : Forces 13 101 11 [1,3,8,0,10,9,5,0,6,7,0,2] [] Required := by
  refine advance 1 3 ?_ step201474
  decide +kernel

theorem step127359 : Forces 13 101 11 [1,3,8,0,0,9,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step127360 : Forces 13 101 11 [1,3,8,0,0,9,5,0,6,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70048 : Forces 13 101 10 [1,3,8,0,0,9,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step127356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127357⟩, step127358⟩, True.intro⟩, True.intro⟩, step127359⟩, True.intro⟩, True.intro⟩, step127360⟩, True.intro⟩
  decide +kernel

theorem step70049 : Forces 13 101 10 [1,3,8,0,0,0,5,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step70050 : Forces 13 101 10 [1,3,8,0,0,0,5,0,6,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32708 : Forces 13 101 9 [1,3,8,0,0,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step70045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70046⟩, step70047⟩, step70048⟩, True.intro⟩, step70049⟩, True.intro⟩, True.intro⟩, step70050⟩, True.intro⟩
  decide +kernel

theorem step70051 : Forces 13 101 10 [1,3,0,8,0,0,5,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step70052 : Forces 13 101 10 [1,3,9,8,0,0,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step127361 : Forces 13 101 11 [1,3,0,8,9,0,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127362 : Forces 13 101 11 [1,3,10,8,9,0,5,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201475 : Forces 13 101 12 [1,3,0,8,9,10,5,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201476 : Forces 13 101 12 [1,3,11,8,9,10,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201477 : Forces 13 101 12 [1,3,0,8,9,10,5,11,6,7,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step201478 : Forces 13 101 12 [1,3,0,8,9,10,5,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127363 : Forces 13 101 11 [1,3,0,8,9,10,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step201475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201477⟩, True.intro⟩, True.intro⟩, step201478⟩, True.intro⟩
  decide +kernel

theorem step127364 : Forces 13 101 11 [1,3,0,8,9,0,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step127365 : Forces 13 101 11 [1,3,0,8,9,0,5,0,6,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70053 : Forces 13 101 10 [1,3,0,8,9,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step127361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127362⟩, True.intro⟩, True.intro⟩, step127363⟩, True.intro⟩, step127364⟩, True.intro⟩, True.intro⟩, step127365⟩, True.intro⟩
  decide +kernel

theorem step70054 : Forces 13 101 10 [1,3,0,8,0,9,5,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step70055 : Forces 13 101 10 [1,3,0,8,0,0,5,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127366 : Forces 13 101 11 [1,3,0,8,0,0,5,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127367 : Forces 13 101 11 [1,3,10,8,0,0,5,0,6,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step127368 : Forces 13 101 11 [1,3,0,8,10,0,5,0,6,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step292021 : Forces 13 101 13 [1,3,0,8,0,10,5,0,6,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292022 : Forces 13 101 13 [1,3,12,8,0,10,5,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step292023 : Forces 13 101 13 [1,3,0,8,12,10,5,0,6,7,9,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step292024 : Forces 13 101 13 [1,3,0,8,0,10,5,12,6,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step201479 : Forces 13 101 12 [1,3,0,8,0,10,5,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step292021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292022⟩, True.intro⟩, step292023⟩, True.intro⟩, True.intro⟩, step292024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127369 : Forces 13 101 11 [1,3,0,8,0,10,5,0,6,7,9,2] [] Required := by
  refine advance 10 12 ?_ step201479
  decide +kernel

theorem step127370 : Forces 13 101 11 [1,3,0,8,0,0,5,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step70056 : Forces 13 101 10 [1,3,0,8,0,0,5,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step127366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127367⟩, True.intro⟩, step127368⟩, step127369⟩, True.intro⟩, step127370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32709 : Forces 13 101 9 [1,3,0,8,0,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step70051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70052⟩, True.intro⟩, step70053⟩, step70054⟩, True.intro⟩, step70055⟩, True.intro⟩, True.intro⟩, step70056⟩, True.intro⟩
  decide +kernel

theorem step70057 : Forces 13 101 10 [1,3,0,0,8,0,5,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step70058 : Forces 13 101 10 [1,3,9,0,8,0,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step127371 : Forces 13 101 11 [1,3,0,9,8,0,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127372 : Forces 13 101 11 [1,3,10,9,8,0,5,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201480 : Forces 13 101 12 [1,3,0,9,8,10,5,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201481 : Forces 13 101 12 [1,3,11,9,8,10,5,0,6,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201482 : Forces 13 101 12 [1,3,0,9,8,10,5,11,6,7,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step201483 : Forces 13 101 12 [1,3,0,9,8,10,5,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127373 : Forces 13 101 11 [1,3,0,9,8,10,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step201480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201482⟩, True.intro⟩, True.intro⟩, step201483⟩, True.intro⟩
  decide +kernel

theorem step127374 : Forces 13 101 11 [1,3,0,9,8,0,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step127375 : Forces 13 101 11 [1,3,0,9,8,0,5,0,6,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70059 : Forces 13 101 10 [1,3,0,9,8,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step127371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127372⟩, True.intro⟩, True.intro⟩, step127373⟩, True.intro⟩, step127374⟩, True.intro⟩, True.intro⟩, step127375⟩, True.intro⟩
  decide +kernel

theorem step127376 : Forces 13 101 11 [1,3,0,0,8,9,5,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127377 : Forces 13 101 11 [1,3,10,0,8,9,5,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201484 : Forces 13 101 12 [1,3,0,10,8,9,5,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201485 : Forces 13 101 12 [1,3,11,10,8,9,5,0,6,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201486 : Forces 13 101 12 [1,3,0,10,8,9,5,11,6,7,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step201487 : Forces 13 101 12 [1,3,0,10,8,9,5,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127378 : Forces 13 101 11 [1,3,0,10,8,9,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step201484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201486⟩, True.intro⟩, True.intro⟩, step201487⟩, True.intro⟩
  decide +kernel

theorem step127379 : Forces 13 101 11 [1,3,0,0,8,9,5,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step127380 : Forces 13 101 11 [1,3,0,0,8,9,5,0,6,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step70060 : Forces 13 101 10 [1,3,0,0,8,9,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step127376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127377⟩, step127378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127379⟩, True.intro⟩, True.intro⟩, step127380⟩, True.intro⟩
  decide +kernel

theorem step70061 : Forces 13 101 10 [1,3,0,0,8,0,5,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step127381 : Forces 13 101 11 [1,3,0,0,8,0,5,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127382 : Forces 13 101 11 [1,3,10,0,8,0,5,0,6,7,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step127383 : Forces 13 101 11 [1,3,0,10,8,0,5,0,6,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step127384 : Forces 13 101 11 [1,3,0,0,8,10,5,0,6,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step127385 : Forces 13 101 11 [1,3,0,0,8,0,5,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step70062 : Forces 13 101 10 [1,3,0,0,8,0,5,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step127381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127382⟩, step127383⟩, True.intro⟩, step127384⟩, True.intro⟩, step127385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32710 : Forces 13 101 9 [1,3,0,0,8,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step70057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70058⟩, step70059⟩, True.intro⟩, step70060⟩, True.intro⟩, step70061⟩, True.intro⟩, True.intro⟩, step70062⟩, True.intro⟩
  decide +kernel

theorem step32711 : Forces 13 101 9 [1,3,0,0,0,8,5,0,6,7,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step32712 : Forces 13 101 9 [1,3,0,0,0,0,5,8,6,7,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step70063 : Forces 13 101 10 [1,3,0,0,0,0,5,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step70064 : Forces 13 101 10 [1,3,9,0,0,0,5,0,6,7,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step201488 : Forces 13 101 12 [1,3,0,9,0,0,5,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201489 : Forces 13 101 12 [1,3,11,9,0,0,5,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292025 : Forces 13 101 13 [1,3,0,9,11,0,5,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292026 : Forces 13 101 13 [1,3,12,9,11,0,5,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292027 : Forces 13 101 13 [1,3,0,9,11,12,5,0,6,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292028 : Forces 13 101 13 [1,3,0,9,11,0,5,12,6,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201490 : Forces 13 101 12 [1,3,0,9,11,0,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step292025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292026⟩, True.intro⟩, True.intro⟩, step292027⟩, True.intro⟩, step292028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292029 : Forces 13 101 13 [1,3,0,9,0,11,5,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292030 : Forces 13 101 13 [1,3,12,9,0,11,5,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292031 : Forces 13 101 13 [1,3,0,9,12,11,5,0,6,7,8,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step292032 : Forces 13 101 13 [1,3,0,9,0,11,5,12,6,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201491 : Forces 13 101 12 [1,3,0,9,0,11,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step292029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292030⟩, True.intro⟩, step292031⟩, True.intro⟩, True.intro⟩, step292032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201492 : Forces 13 101 12 [1,3,0,9,0,0,5,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step127386 : Forces 13 101 11 [1,3,0,9,0,0,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step201488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201489⟩, True.intro⟩, step201490⟩, step201491⟩, True.intro⟩, step201492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70065 : Forces 13 101 10 [1,3,0,9,0,0,5,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127386
  decide +kernel

theorem step201493 : Forces 13 101 12 [1,3,0,0,9,0,5,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201494 : Forces 13 101 12 [1,3,11,0,9,0,5,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292033 : Forces 13 101 13 [1,3,0,11,9,0,5,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292034 : Forces 13 101 13 [1,3,12,11,9,0,5,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292035 : Forces 13 101 13 [1,3,0,11,9,12,5,0,6,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292036 : Forces 13 101 13 [1,3,0,11,9,0,5,12,6,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201495 : Forces 13 101 12 [1,3,0,11,9,0,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step292033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292034⟩, True.intro⟩, True.intro⟩, step292035⟩, True.intro⟩, step292036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201496 : Forces 13 101 12 [1,3,0,0,9,11,5,0,6,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step201497 : Forces 13 101 12 [1,3,0,0,9,0,5,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step127387 : Forces 13 101 11 [1,3,0,0,9,0,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step201493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201494⟩, step201495⟩, True.intro⟩, step201496⟩, True.intro⟩, step201497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70066 : Forces 13 101 10 [1,3,0,0,9,0,5,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127387
  decide +kernel

theorem step70067 : Forces 13 101 10 [1,3,0,0,0,9,5,0,6,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x26420e3cb1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step70068 : Forces 13 101 10 [1,3,0,0,0,0,5,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32713 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step70063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70064⟩, step70065⟩, step70066⟩, step70067⟩, True.intro⟩, step70068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14553 : Forces 13 101 8 [1,3,0,0,0,0,5,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step32707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32708⟩, step32709⟩, step32710⟩, step32711⟩, True.intro⟩, step32712⟩, True.intro⟩, True.intro⟩, step32713⟩, True.intro⟩
  decide +kernel

theorem step32714 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step127388 : Forces 13 101 11 [1,3,8,0,0,0,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step127389 : Forces 13 101 11 [1,3,8,10,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c52499283913c52902946),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step370873 : Forces 13 101 14 [1,3,8,0,10,0,5,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step415047 : Forces 13 101 15 [1,3,8,13,10,0,5,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step415048 : Forces 13 101 15 [1,3,8,13,10,14,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step415049 : Forces 13 101 15 [1,3,8,13,10,0,5,14,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step415050 : Forces 13 101 15 [1,3,8,13,10,0,5,0,6,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step370874 : Forces 13 101 14 [1,3,8,13,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step415047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415048⟩, True.intro⟩, step415049⟩, True.intro⟩, step415050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415051 : Forces 13 101 15 [1,3,8,0,10,13,5,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step436756 : Forces 13 101 16 [1,3,8,14,10,13,5,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436757 : Forces 13 101 16 [1,3,8,14,10,13,5,15,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step436758 : Forces 13 101 16 [1,3,8,14,10,13,5,0,6,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step415052 : Forces 13 101 15 [1,3,8,14,10,13,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step436756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436757⟩, True.intro⟩, step436758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436759 : Forces 13 101 16 [1,3,8,0,10,13,5,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436760 : Forces 13 101 16 [1,3,8,15,10,13,5,14,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step436761 : Forces 13 101 16 [1,3,8,0,10,13,5,14,6,15,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step415053 : Forces 13 101 15 [1,3,8,0,10,13,5,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step436759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415054 : Forces 13 101 15 [1,3,8,0,10,13,5,0,6,14,7,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step370875 : Forces 13 101 14 [1,3,8,0,10,13,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step415051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415053⟩, True.intro⟩, step415054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415055 : Forces 13 101 15 [1,3,8,0,10,0,5,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step415056 : Forces 13 101 15 [1,3,8,14,10,0,5,13,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step415057 : Forces 13 101 15 [1,3,8,0,10,14,5,13,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step436762 : Forces 13 101 16 [1,3,8,0,10,0,5,13,6,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436763 : Forces 13 101 16 [1,3,8,15,10,0,5,13,6,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step436764 : Forces 13 101 16 [1,3,8,0,10,15,5,13,6,14,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step415058 : Forces 13 101 15 [1,3,8,0,10,0,5,13,6,14,7,2] [] Required := by
  refine splitGap ?_ step436762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436763⟩, True.intro⟩, step436764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370876 : Forces 13 101 14 [1,3,8,0,10,0,5,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step415055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415056⟩, True.intro⟩, step415057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370877 : Forces 13 101 14 [1,3,8,0,10,0,5,0,6,13,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step292037 : Forces 13 101 13 [1,3,8,0,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step370873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370874⟩, True.intro⟩, step370875⟩, True.intro⟩, step370876⟩, True.intro⟩, step370877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201498 : Forces 13 101 12 [1,3,8,0,10,0,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step292037
  decide +kernel

theorem step127390 : Forces 13 101 11 [1,3,8,0,10,0,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step201498
  decide +kernel

theorem step127391 : Forces 13 101 11 [1,3,8,0,0,10,5,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step127392 : Forces 13 101 11 [1,3,8,0,0,0,5,10,6,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a5922106),(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step127393 : Forces 13 101 11 [1,3,8,0,0,0,5,0,6,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step70069 : Forces 13 101 10 [1,3,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step127388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127389⟩, step127390⟩, step127391⟩, True.intro⟩, step127392⟩, True.intro⟩, step127393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32715 : Forces 13 101 9 [1,3,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70069
  decide +kernel

theorem step127394 : Forces 13 101 11 [1,3,0,8,0,0,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201499 : Forces 13 101 12 [1,3,10,8,0,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step201500 : Forces 13 101 12 [1,3,10,8,11,0,5,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step292038 : Forces 13 101 13 [1,3,10,8,0,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step292039 : Forces 13 101 13 [1,3,10,8,12,11,5,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step292040 : Forces 13 101 13 [1,3,10,8,0,11,5,12,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step292041 : Forces 13 101 13 [1,3,10,8,0,11,5,0,6,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step201501 : Forces 13 101 12 [1,3,10,8,0,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292039⟩, True.intro⟩, True.intro⟩, step292040⟩, True.intro⟩, step292041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201502 : Forces 13 101 12 [1,3,10,8,0,0,5,11,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step201503 : Forces 13 101 12 [1,3,10,8,0,0,5,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step127395 : Forces 13 101 11 [1,3,10,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201500⟩, step201501⟩, True.intro⟩, step201502⟩, True.intro⟩, step201503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201504 : Forces 13 101 12 [1,3,0,8,10,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292042 : Forces 13 101 13 [1,3,11,8,10,0,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292043 : Forces 13 101 13 [1,3,11,8,10,12,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step292044 : Forces 13 101 13 [1,3,11,8,10,0,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step292045 : Forces 13 101 13 [1,3,11,8,10,0,5,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step201505 : Forces 13 101 12 [1,3,11,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292043⟩, True.intro⟩, step292044⟩, True.intro⟩, step292045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292046 : Forces 13 101 13 [1,3,0,8,10,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292047 : Forces 13 101 13 [1,3,12,8,10,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292048 : Forces 13 101 13 [1,3,0,8,10,11,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step292049 : Forces 13 101 13 [1,3,0,8,10,11,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step201506 : Forces 13 101 12 [1,3,0,8,10,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292048⟩, True.intro⟩, step292049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292050 : Forces 13 101 13 [1,3,0,8,10,0,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292051 : Forces 13 101 13 [1,3,12,8,10,0,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292052 : Forces 13 101 13 [1,3,0,8,10,12,5,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step292053 : Forces 13 101 13 [1,3,0,8,10,0,5,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201507 : Forces 13 101 12 [1,3,0,8,10,0,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292051⟩, True.intro⟩, True.intro⟩, step292052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201508 : Forces 13 101 12 [1,3,0,8,10,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step127396 : Forces 13 101 11 [1,3,0,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201505⟩, True.intro⟩, True.intro⟩, step201506⟩, True.intro⟩, step201507⟩, True.intro⟩, step201508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201509 : Forces 13 101 12 [1,3,0,8,0,10,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step201510 : Forces 13 101 12 [1,3,11,8,0,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292054 : Forces 13 101 13 [1,3,0,8,11,10,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292055 : Forces 13 101 13 [1,3,12,8,11,10,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370878 : Forces 13 101 14 [1,3,0,8,11,10,5,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370879 : Forces 13 101 14 [1,3,13,8,11,10,5,12,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370880 : Forces 13 101 14 [1,3,0,8,11,10,5,12,6,13,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step292056 : Forces 13 101 13 [1,3,0,8,11,10,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step370878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292057 : Forces 13 101 13 [1,3,0,8,11,10,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step201511 : Forces 13 101 12 [1,3,0,8,11,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292056⟩, True.intro⟩, step292057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292058 : Forces 13 101 13 [1,3,0,8,0,10,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292059 : Forces 13 101 13 [1,3,12,8,0,10,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292060 : Forces 13 101 13 [1,3,0,8,12,10,5,11,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step292061 : Forces 13 101 13 [1,3,0,8,0,10,5,11,6,12,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step201512 : Forces 13 101 12 [1,3,0,8,0,10,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292059⟩, True.intro⟩, step292060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292062 : Forces 13 101 13 [1,3,0,8,0,10,5,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292063 : Forces 13 101 13 [1,3,12,8,0,10,5,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step292064 : Forces 13 101 13 [1,3,0,8,12,10,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292065 : Forces 13 101 13 [1,3,0,8,0,10,5,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step201513 : Forces 13 101 12 [1,3,0,8,0,10,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step292062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292063⟩, True.intro⟩, step292064⟩, True.intro⟩, True.intro⟩, step292065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127397 : Forces 13 101 11 [1,3,0,8,0,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201510⟩, True.intro⟩, step201511⟩, True.intro⟩, True.intro⟩, step201512⟩, True.intro⟩, step201513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201514 : Forces 13 101 12 [1,3,0,8,0,0,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201515 : Forces 13 101 12 [1,3,11,8,0,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292066 : Forces 13 101 13 [1,3,0,8,11,0,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292067 : Forces 13 101 13 [1,3,12,8,11,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370881 : Forces 13 101 14 [1,3,0,8,11,12,5,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370882 : Forces 13 101 14 [1,3,13,8,11,12,5,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370883 : Forces 13 101 14 [1,3,0,8,11,12,5,10,6,13,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step292068 : Forces 13 101 13 [1,3,0,8,11,12,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step370881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292069 : Forces 13 101 13 [1,3,0,8,11,0,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201516 : Forces 13 101 12 [1,3,0,8,11,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step292066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292067⟩, True.intro⟩, True.intro⟩, step292068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201517 : Forces 13 101 12 [1,3,0,8,0,11,5,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step201518 : Forces 13 101 12 [1,3,0,8,0,0,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127398 : Forces 13 101 11 [1,3,0,8,0,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step201514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201515⟩, True.intro⟩, step201516⟩, step201517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201519 : Forces 13 101 12 [1,3,0,8,0,0,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201520 : Forces 13 101 12 [1,3,11,8,0,0,5,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step201521 : Forces 13 101 12 [1,3,0,8,11,0,5,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step201522 : Forces 13 101 12 [1,3,0,8,0,11,5,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step201523 : Forces 13 101 12 [1,3,0,8,0,0,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127399 : Forces 13 101 11 [1,3,0,8,0,0,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step201519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201520⟩, True.intro⟩, step201521⟩, step201522⟩, True.intro⟩, step201523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70070 : Forces 13 101 10 [1,3,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step127394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127395⟩, True.intro⟩, step127396⟩, step127397⟩, True.intro⟩, step127398⟩, True.intro⟩, step127399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32716 : Forces 13 101 9 [1,3,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70070
  decide +kernel

end Pure13L101
