import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8039 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c4a0c44f34518828c2),(2,p 0x36d9ab51554941c420c3cd24418820c2),(2,p 0x6cd5ac9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8040 : Forces 14 118 9 [1,3,8,0,0,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0x1b6cd5a8dae520e29062278e41862083102),(357,p 0x1b6cd5a8baa4a0e21061e58841842082102),(357,p 0x1b6cc5a8aa6420e21061e58841842082102),(358,p 0xdb25ad455121071a2108),(357,p 0x365ad655121071a2108),(357,p 0x365ad65512107162108),(357,p 0xd96b5932108162108)] ?_
  decide +kernel

theorem step8041 : Forces 14 118 9 [1,3,0,8,0,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8dae520e250622394834518828c2),(1,p 0x1b6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8042 : Forces 14 118 9 [1,3,0,0,8,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd5a8db65a0e29061482913c718838c2),(953,p 0x6db2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step8043 : Forces 14 118 9 [1,3,0,0,0,7,6,8,0,5,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step8044 : Forces 14 118 9 [1,3,0,0,0,7,6,0,8,5,0,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step8045 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,5,8,0,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step16522 : Forces 14 118 10 [1,3,0,0,0,7,6,0,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step16523 : Forces 14 118 10 [1,3,9,0,0,7,6,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step16524 : Forces 14 118 10 [1,3,0,9,0,7,6,0,0,5,0,8,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8daa520e290622394834518828c2),(454,p 0x6cd5a8baa4a0e21061e394824418820c2),(455,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step56410 : Forces 14 118 12 [1,3,0,0,9,7,6,0,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56411 : Forces 14 118 12 [1,3,11,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine priced 9998 [(545,p 0x366ad46d7290714830941488e41862083102),(61,p 0xd9ab51544841c68a41842082102),(1394,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step56412 : Forces 14 118 12 [1,3,0,11,9,7,6,0,0,5,0,8,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step56413 : Forces 14 118 12 [1,3,0,0,9,7,6,11,0,5,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x366ad46cd4a05a4e29261492913c718838c2),(953,p 0x1b2d6a14948b1c318818c2)] ?_
  decide +kernel

theorem step56414 : Forces 14 118 12 [1,3,0,0,9,7,6,0,11,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56415 : Forces 14 118 12 [1,3,0,0,9,7,6,0,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30495 : Forces 14 118 11 [1,3,0,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56411⟩, step56412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56413⟩, step56414⟩, True.intro⟩, step56415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16525 : Forces 14 118 10 [1,3,0,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30495
  decide +kernel

theorem step16526 : Forces 14 118 10 [1,3,0,0,0,7,6,9,0,5,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step16527 : Forces 14 118 10 [1,3,0,0,0,7,6,0,9,5,0,8,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a86ad254a41c520c44f34518828c2),(351,p 0x6cd5a86ad254a41c4a0c44f2c418820c2),(351,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(351,p 0xb5ac42103491c318818c2),(175,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step16528 : Forces 14 118 10 [1,3,0,0,0,7,6,0,0,5,9,8,2] [] Required := by
  refine priced 100 [(2,p 0x1b54941c420c3cd24418820c2),(3,p 0x1b54841c420c3cd24418820c2),(2,p 0x1754841c420c3cd24418820c2),(1,p 0x174c841c420c3cd24418820c2),(8,p 0x174c841c420c3cd24318818c2),(3,p 0x174c841c420c34d24318818c2),(1,p 0x154c841c420c34d24318818c2),(1,p 0x2a421034d24318818c2)] ?_
  decide +kernel

theorem step8046 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16523⟩, step16524⟩, step16525⟩, True.intro⟩, True.intro⟩, step16526⟩, step16527⟩, True.intro⟩, step16528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3385 : Forces 14 118 8 [1,3,0,0,0,7,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step8039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8040⟩, step8041⟩, step8042⟩, True.intro⟩, True.intro⟩, step8043⟩, step8044⟩, True.intro⟩, step8045⟩, step8046⟩, True.intro⟩
  decide +kernel

theorem step3386 : Forces 14 118 8 [1,3,0,0,0,0,6,7,0,5,0,0,2] [] Required := by
  refine priced 10003 [(286,p 0x36d9ab517292814939144f2c518828c2),(285,p 0x36d9ab517292814939144f2c418820c2),(286,p 0x36d9ab517292814939144d2c418820c2),(572,p 0x36d9ab517292814939144b24418820c2)] ?_
  decide +kernel

theorem step3387 : Forces 14 118 8 [1,3,0,0,0,0,6,0,7,5,0,0,2] [] Required := by
  refine priced 10004 [(303,p 0x36d9ab50d5a4b94839544f34518828c2),(152,p 0x36d9ab50d5a4a94839544f2c518828c2),(303,p 0x36d9ab50d5a4a94839344f2c518828c2),(303,p 0x36d9ab50d5a4a9483933cd2c418820c2),(151,p 0x1b2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step3388 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,5,7,0,2] [] Required := by
  refine priced 10002 [(216,p 0x366b16358a36b96839344f34518828c2),(16,p 0x366b16358a36b94839344f34518828c2),(216,p 0x366b16358a36b94839144f2c518828c2),(201,p 0x366b16358a32a92839144f2c418820c2),(155,p 0x366b16358a2ea9283913cd2c418820c2),(31,p 0x366b16358a2ea9283913cd24418820c2),(185,p 0x366b16358a2ea9283913cb24418820c2),(170,p 0x366b16358a2aa9283913cb24418820c2),(16,p 0x366b16358a2a89083913cb24418820c2),(262,p 0x366b16358a2a89083913cb1c318818c2),(16,p 0x366b16358a2a890838f3cb1c318818c2)] ?_
  decide +kernel

theorem step8047 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step8048 : Forces 14 118 9 [1,3,8,0,0,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0xd9ab51754a41c89e68a41852082902),(869,p 0xd9ab51754941c89e58a41842082102),(870,p 0x5ad64c84207962108),(869,p 0x1321081a294a),(435,p 0x1a294a)] ?_
  decide +kernel

theorem step8049 : Forces 14 118 9 [1,3,0,8,0,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step30496 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56416 : Forces 14 118 12 [1,3,10,0,8,0,6,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56417 : Forces 14 118 12 [1,3,10,11,8,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 10001 [(376,p 0x6cd5a8dae520e4c83143988),(422,p 0x6cd5a8caa520e4c83143988),(94,p 0x6cd5a8ba64a0e4473143188),(235,p 0x3662d4553250722398a),(141,p 0x365ad4553210722398a),(47,p 0x6ad64d321071e318a),(93,p 0x6ad64c8420398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step96884 : Forces 14 118 13 [1,3,10,0,8,11,6,0,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step96885 : Forces 14 118 13 [1,3,10,12,8,11,6,0,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step175077 : Forces 14 118 16 [1,3,10,0,8,11,6,12,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175078 : Forces 14 118 16 [1,3,10,15,8,11,6,12,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step181675 : Forces 14 118 17 [1,3,10,0,8,11,6,12,15,5,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181676 : Forces 14 118 17 [1,3,10,16,8,11,6,12,15,5,0,7,2] [] Required := by
  refine collision 0 5 6 10 38 ?_
  decide +kernel

theorem step181677 : Forces 14 118 17 [1,3,10,0,8,11,6,12,15,5,16,7,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step175079 : Forces 14 118 16 [1,3,10,0,8,11,6,12,15,5,0,7,2] [] Required := by
  refine splitGap ?_ step181675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175080 : Forces 14 118 16 [1,3,10,0,8,11,6,12,0,5,15,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step164387 : Forces 14 118 15 [1,3,10,0,8,11,6,12,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175079⟩, True.intro⟩, step175080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138416 : Forces 14 118 14 [1,3,10,0,8,11,6,12,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164387
  decide +kernel

theorem step96886 : Forces 14 118 13 [1,3,10,0,8,11,6,12,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138416
  decide +kernel

theorem step96887 : Forces 14 118 13 [1,3,10,0,8,11,6,0,12,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96888 : Forces 14 118 13 [1,3,10,0,8,11,6,0,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56418 : Forces 14 118 12 [1,3,10,0,8,11,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96886⟩, step96887⟩, True.intro⟩, step96888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96889 : Forces 14 118 13 [1,3,10,0,8,0,6,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96890 : Forces 14 118 13 [1,3,10,12,8,0,6,11,0,5,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step175081 : Forces 14 118 16 [1,3,10,0,8,12,6,11,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175082 : Forces 14 118 16 [1,3,10,15,8,12,6,11,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step175083 : Forces 14 118 16 [1,3,10,0,8,12,6,11,15,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175084 : Forces 14 118 16 [1,3,10,0,8,12,6,11,0,5,15,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step164388 : Forces 14 118 15 [1,3,10,0,8,12,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175083⟩, True.intro⟩, step175084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138417 : Forces 14 118 14 [1,3,10,0,8,12,6,11,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164388
  decide +kernel

theorem step96891 : Forces 14 118 13 [1,3,10,0,8,12,6,11,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138417
  decide +kernel

theorem step96892 : Forces 14 118 13 [1,3,10,0,8,0,6,11,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96893 : Forces 14 118 13 [1,3,10,0,8,0,6,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56419 : Forces 14 118 12 [1,3,10,0,8,0,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96890⟩, True.intro⟩, step96891⟩, True.intro⟩, True.intro⟩, step96892⟩, True.intro⟩, step96893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96894 : Forces 14 118 13 [1,3,10,0,8,0,6,0,11,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step96895 : Forces 14 118 13 [1,3,10,12,8,0,6,0,11,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step175085 : Forces 14 118 16 [1,3,10,0,8,12,6,0,11,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175086 : Forces 14 118 16 [1,3,10,15,8,12,6,0,11,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step175087 : Forces 14 118 16 [1,3,10,0,8,12,6,15,11,5,0,7,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step175088 : Forces 14 118 16 [1,3,10,0,8,12,6,0,11,5,15,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164389 : Forces 14 118 15 [1,3,10,0,8,12,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step175085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175087⟩, True.intro⟩, True.intro⟩, step175088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138418 : Forces 14 118 14 [1,3,10,0,8,12,6,0,11,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164389
  decide +kernel

theorem step96896 : Forces 14 118 13 [1,3,10,0,8,12,6,0,11,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138418
  decide +kernel

theorem step96897 : Forces 14 118 13 [1,3,10,0,8,0,6,12,11,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c831478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step96898 : Forces 14 118 13 [1,3,10,0,8,0,6,0,11,5,12,7,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step56420 : Forces 14 118 12 [1,3,10,0,8,0,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step96894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96895⟩, True.intro⟩, step96896⟩, True.intro⟩, step96897⟩, True.intro⟩, True.intro⟩, step96898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56421 : Forces 14 118 12 [1,3,10,0,8,0,6,0,0,5,11,7,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30497 : Forces 14 118 11 [1,3,10,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56417⟩, True.intro⟩, step56418⟩, True.intro⟩, step56419⟩, step56420⟩, True.intro⟩, step56421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30498 : Forces 14 118 11 [1,3,0,10,8,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56422 : Forces 14 118 12 [1,3,0,0,8,10,6,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step96899 : Forces 14 118 13 [1,3,11,0,8,10,6,0,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step96900 : Forces 14 118 13 [1,3,11,12,8,10,6,0,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step96901 : Forces 14 118 13 [1,3,11,0,8,10,6,12,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step138419 : Forces 14 118 14 [1,3,11,0,8,10,6,0,12,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138420 : Forces 14 118 14 [1,3,11,13,8,10,6,0,12,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step138421 : Forces 14 118 14 [1,3,11,0,8,10,6,13,12,5,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48b5a078c41862083102),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step138422 : Forces 14 118 14 [1,3,11,0,8,10,6,0,12,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step96902 : Forces 14 118 13 [1,3,11,0,8,10,6,0,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step138419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138421⟩, True.intro⟩, True.intro⟩, step138422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96903 : Forces 14 118 13 [1,3,11,0,8,10,6,0,0,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56423 : Forces 14 118 12 [1,3,11,0,8,10,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96901⟩, step96902⟩, True.intro⟩, step96903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56424 : Forces 14 118 12 [1,3,0,11,8,10,6,0,0,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step96904 : Forces 14 118 13 [1,3,0,0,8,10,6,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96905 : Forces 14 118 13 [1,3,12,0,8,10,6,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96906 : Forces 14 118 13 [1,3,0,12,8,10,6,11,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step96907 : Forces 14 118 13 [1,3,0,0,8,10,6,11,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96908 : Forces 14 118 13 [1,3,0,0,8,10,6,11,0,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56425 : Forces 14 118 12 [1,3,0,0,8,10,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96905⟩, step96906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96907⟩, True.intro⟩, step96908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56426 : Forces 14 118 12 [1,3,0,0,8,10,6,0,11,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56427 : Forces 14 118 12 [1,3,0,0,8,10,6,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step30499 : Forces 14 118 11 [1,3,0,0,8,10,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56423⟩, step56424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56425⟩, step56426⟩, True.intro⟩, step56427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56428 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step96909 : Forces 14 118 13 [1,3,11,0,8,0,6,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96910 : Forces 14 118 13 [1,3,11,12,8,0,6,10,0,5,0,7,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138423 : Forces 14 118 14 [1,3,11,0,8,12,6,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138424 : Forces 14 118 14 [1,3,11,13,8,12,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step138425 : Forces 14 118 14 [1,3,11,0,8,12,6,10,13,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138426 : Forces 14 118 14 [1,3,11,0,8,12,6,10,0,5,13,7,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step96911 : Forces 14 118 13 [1,3,11,0,8,12,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138425⟩, True.intro⟩, step138426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96912 : Forces 14 118 13 [1,3,11,0,8,0,6,10,12,5,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xd9ab50d5a45ad054931478c41852082902),(638,p 0xd9ab50d5a45ad054831468a41852082902),(213,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step96913 : Forces 14 118 13 [1,3,11,0,8,0,6,10,0,5,12,7,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56429 : Forces 14 118 12 [1,3,11,0,8,0,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96910⟩, True.intro⟩, step96911⟩, True.intro⟩, True.intro⟩, step96912⟩, True.intro⟩, step96913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56430 : Forces 14 118 12 [1,3,0,11,8,0,6,10,0,5,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step96914 : Forces 14 118 13 [1,3,0,0,8,11,6,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96915 : Forces 14 118 13 [1,3,12,0,8,11,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step96916 : Forces 14 118 13 [1,3,0,12,8,11,6,10,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step96917 : Forces 14 118 13 [1,3,0,0,8,11,6,10,12,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96918 : Forces 14 118 13 [1,3,0,0,8,11,6,10,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56431 : Forces 14 118 12 [1,3,0,0,8,11,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96915⟩, step96916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96917⟩, True.intro⟩, step96918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56432 : Forces 14 118 12 [1,3,0,0,8,0,6,10,11,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56433 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30500 : Forces 14 118 11 [1,3,0,0,8,0,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56429⟩, step56430⟩, True.intro⟩, step56431⟩, True.intro⟩, True.intro⟩, step56432⟩, True.intro⟩, step56433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30501 : Forces 14 118 11 [1,3,0,0,8,0,6,0,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step30502 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,5,10,7,2] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(351,p 0x1754941c890628d2c518828c2),(702,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16529 : Forces 14 118 10 [1,3,0,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30497⟩, step30498⟩, True.intro⟩, step30499⟩, True.intro⟩, step30500⟩, step30501⟩, True.intro⟩, step30502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8050 : Forces 14 118 9 [1,3,0,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16529
  decide +kernel

theorem step30503 : Forces 14 118 11 [1,3,0,0,0,8,6,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step30504 : Forces 14 118 11 [1,3,10,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step56434 : Forces 14 118 12 [1,3,0,10,0,8,6,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56435 : Forces 14 118 12 [1,3,11,10,0,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56436 : Forces 14 118 12 [1,3,0,10,11,8,6,0,0,5,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step56437 : Forces 14 118 12 [1,3,0,10,0,8,6,11,0,5,0,7,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad464a4a0524e29262239482c518828c2),(371,p 0x1b356a2e5250292722394824418820c2),(740,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step56438 : Forces 14 118 12 [1,3,0,10,0,8,6,0,11,5,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(2,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step56439 : Forces 14 118 12 [1,3,0,10,0,8,6,0,0,5,11,7,2] [] Required := by
  refine priced 10001 [(323,p 0xdaa4a0e21062239482c418820c2),(322,p 0xdaa4a0e21061e394824418820c2),(645,p 0xbaa420e21061e394824418820c2),(323,p 0xbaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step30505 : Forces 14 118 11 [1,3,0,10,0,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56435⟩, True.intro⟩, step56436⟩, True.intro⟩, True.intro⟩, step56437⟩, step56438⟩, True.intro⟩, step56439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56440 : Forces 14 118 12 [1,3,0,0,10,8,6,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56441 : Forces 14 118 12 [1,3,11,0,10,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56442 : Forces 14 118 12 [1,3,0,11,10,8,6,0,0,5,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step96919 : Forces 14 118 13 [1,3,0,0,10,8,6,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138427 : Forces 14 118 14 [1,3,12,0,10,8,6,11,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138428 : Forces 14 118 14 [1,3,12,13,10,8,6,11,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step138429 : Forces 14 118 14 [1,3,12,0,10,8,6,11,13,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138430 : Forces 14 118 14 [1,3,12,0,10,8,6,11,0,5,13,7,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step96920 : Forces 14 118 13 [1,3,12,0,10,8,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138429⟩, True.intro⟩, step138430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96921 : Forces 14 118 13 [1,3,0,12,10,8,6,11,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96922 : Forces 14 118 13 [1,3,0,0,10,8,6,11,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96923 : Forces 14 118 13 [1,3,0,0,10,8,6,11,0,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56443 : Forces 14 118 12 [1,3,0,0,10,8,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96920⟩, step96921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96922⟩, True.intro⟩, step96923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96924 : Forces 14 118 13 [1,3,0,0,10,8,6,0,11,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96925 : Forces 14 118 13 [1,3,12,0,10,8,6,0,11,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step96926 : Forces 14 118 13 [1,3,0,12,10,8,6,0,11,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96927 : Forces 14 118 13 [1,3,0,0,10,8,6,12,11,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96928 : Forces 14 118 13 [1,3,0,0,10,8,6,0,11,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56444 : Forces 14 118 12 [1,3,0,0,10,8,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step96924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96925⟩, step96926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96927⟩, True.intro⟩, True.intro⟩, step96928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56445 : Forces 14 118 12 [1,3,0,0,10,8,6,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step30506 : Forces 14 118 11 [1,3,0,0,10,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56441⟩, step56442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56443⟩, step56444⟩, True.intro⟩, step56445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56446 : Forces 14 118 12 [1,3,0,0,0,8,6,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step56447 : Forces 14 118 12 [1,3,11,0,0,8,6,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56448 : Forces 14 118 12 [1,3,0,11,0,8,6,10,0,5,0,7,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad464a4a0524e29262239482c518828c2),(371,p 0x1b356a2e5250292722394824418820c2),(740,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step96929 : Forces 14 118 13 [1,3,0,0,11,8,6,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96930 : Forces 14 118 13 [1,3,12,0,11,8,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step96931 : Forces 14 118 13 [1,3,0,12,11,8,6,10,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96932 : Forces 14 118 13 [1,3,0,0,11,8,6,10,12,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96933 : Forces 14 118 13 [1,3,0,0,11,8,6,10,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56449 : Forces 14 118 12 [1,3,0,0,11,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96930⟩, step96931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96932⟩, True.intro⟩, step96933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56450 : Forces 14 118 12 [1,3,0,0,0,8,6,10,11,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56451 : Forces 14 118 12 [1,3,0,0,0,8,6,10,0,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30507 : Forces 14 118 11 [1,3,0,0,0,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56447⟩, step56448⟩, step56449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56450⟩, True.intro⟩, step56451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56452 : Forces 14 118 12 [1,3,0,0,0,8,6,0,10,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56453 : Forces 14 118 12 [1,3,11,0,0,8,6,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56454 : Forces 14 118 12 [1,3,0,11,0,8,6,0,10,5,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(2,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step96934 : Forces 14 118 13 [1,3,0,0,11,8,6,0,10,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96935 : Forces 14 118 13 [1,3,12,0,11,8,6,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96936 : Forces 14 118 13 [1,3,0,12,11,8,6,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96937 : Forces 14 118 13 [1,3,0,0,11,8,6,12,10,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96938 : Forces 14 118 13 [1,3,0,0,11,8,6,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56455 : Forces 14 118 12 [1,3,0,0,11,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step96934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96935⟩, step96936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96937⟩, True.intro⟩, True.intro⟩, step96938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56456 : Forces 14 118 12 [1,3,0,0,0,8,6,11,10,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step56457 : Forces 14 118 12 [1,3,0,0,0,8,6,0,10,5,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30508 : Forces 14 118 11 [1,3,0,0,0,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step56452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56453⟩, step56454⟩, step56455⟩, True.intro⟩, True.intro⟩, step56456⟩, True.intro⟩, True.intro⟩, step56457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30509 : Forces 14 118 11 [1,3,0,0,0,8,6,0,0,5,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step16530 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30504⟩, step30505⟩, step30506⟩, True.intro⟩, True.intro⟩, step30507⟩, step30508⟩, True.intro⟩, step30509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8051 : Forces 14 118 9 [1,3,0,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16530
  decide +kernel

theorem step8052 : Forces 14 118 9 [1,3,0,0,0,0,6,8,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step8053 : Forces 14 118 9 [1,3,0,0,0,0,6,0,8,5,0,7,2] [] Required := by
  refine priced 9997 [(345,p 0xd9ab50d5a4b94839544f2c518828c2),(517,p 0xd9ab50d5a4a94839344f2c518828c2),(172,p 0xd9ab50d5a4a9483933cd2c418820c2),(173,p 0x2d6b10840f2c91c318818c2),(172,p 0x2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step8054 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,5,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step3389 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step8047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8048⟩, step8049⟩, step8050⟩, step8051⟩, True.intro⟩, step8052⟩, step8053⟩, True.intro⟩, step8054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3390 : Forces 14 118 8 [1,3,0,0,0,0,0,6,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a365a5055344f34518828c2),(2,p 0x6db356a2a52504d13cd24418820c2),(2,p 0x1b356b264a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3391 : Forces 14 118 8 [1,3,7,0,0,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9ab51b2d282a9a268c41852082902),(416,p 0x36d9ab5172d282a9a268a41852082902),(417,p 0x36d9ab51529282289a58841842082102),(833,p 0xd63079a294a)] ?_
  decide +kernel

theorem step3392 : Forces 14 118 8 [1,3,0,7,0,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b2d282a9a2414834518828c2),(1,p 0x36d9ab51529282689a314824418820c2)] ?_
  decide +kernel

end Pure14L118
