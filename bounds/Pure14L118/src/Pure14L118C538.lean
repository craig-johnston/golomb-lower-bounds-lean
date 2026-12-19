import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33191 : Forces 14 118 11 [1,3,0,0,0,9,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step63486 : Forces 14 118 12 [1,3,10,0,0,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step110340 : Forces 14 118 13 [1,3,10,11,0,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step110341 : Forces 14 118 13 [1,3,10,11,12,9,8,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step110342 : Forces 14 118 13 [1,3,10,11,0,9,8,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step177314 : Forces 14 118 16 [1,3,10,11,0,9,8,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step177315 : Forces 14 118 16 [1,3,10,11,15,9,8,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step183057 : Forces 14 118 17 [1,3,10,11,0,9,8,15,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step183058 : Forces 14 118 17 [1,3,10,11,16,9,8,15,12,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step183059 : Forces 14 118 17 [1,3,10,11,0,9,8,15,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177316 : Forces 14 118 16 [1,3,10,11,0,9,8,15,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177317 : Forces 14 118 16 [1,3,10,11,0,9,8,0,12,6,15,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step167534 : Forces 14 118 15 [1,3,10,11,0,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177315⟩, True.intro⟩, True.intro⟩, step177316⟩, True.intro⟩, True.intro⟩, step177317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149120 : Forces 14 118 14 [1,3,10,11,0,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167534
  decide +kernel

theorem step110343 : Forces 14 118 13 [1,3,10,11,0,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149120
  decide +kernel

theorem step110344 : Forces 14 118 13 [1,3,10,11,0,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63487 : Forces 14 118 12 [1,3,10,11,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110341⟩, True.intro⟩, True.intro⟩, step110342⟩, step110343⟩, True.intro⟩, step110344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110345 : Forces 14 118 13 [1,3,10,0,11,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110346 : Forces 14 118 13 [1,3,10,12,11,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step110347 : Forces 14 118 13 [1,3,10,0,11,9,8,12,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177318 : Forces 14 118 16 [1,3,10,0,11,9,8,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177319 : Forces 14 118 16 [1,3,10,15,11,9,8,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step183060 : Forces 14 118 17 [1,3,10,0,11,9,8,15,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183061 : Forces 14 118 17 [1,3,10,16,11,9,8,15,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step183062 : Forces 14 118 17 [1,3,10,0,11,9,8,15,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177320 : Forces 14 118 16 [1,3,10,0,11,9,8,15,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177321 : Forces 14 118 16 [1,3,10,0,11,9,8,0,12,6,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step167535 : Forces 14 118 15 [1,3,10,0,11,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177320⟩, True.intro⟩, True.intro⟩, step177321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149121 : Forces 14 118 14 [1,3,10,0,11,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167535
  decide +kernel

theorem step110348 : Forces 14 118 13 [1,3,10,0,11,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149121
  decide +kernel

theorem step110349 : Forces 14 118 13 [1,3,10,0,11,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63488 : Forces 14 118 12 [1,3,10,0,11,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110347⟩, step110348⟩, True.intro⟩, step110349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110350 : Forces 14 118 13 [1,3,10,0,0,9,8,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110351 : Forces 14 118 13 [1,3,10,12,0,9,8,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step177322 : Forces 14 118 16 [1,3,10,0,12,9,8,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177323 : Forces 14 118 16 [1,3,10,15,12,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step177324 : Forces 14 118 16 [1,3,10,0,12,9,8,11,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177325 : Forces 14 118 16 [1,3,10,0,12,9,8,11,0,6,15,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step167536 : Forces 14 118 15 [1,3,10,0,12,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177324⟩, True.intro⟩, step177325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149122 : Forces 14 118 14 [1,3,10,0,12,9,8,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167536
  decide +kernel

theorem step110352 : Forces 14 118 13 [1,3,10,0,12,9,8,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149122
  decide +kernel

theorem step110353 : Forces 14 118 13 [1,3,10,0,0,9,8,11,12,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step110354 : Forces 14 118 13 [1,3,10,0,0,9,8,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63489 : Forces 14 118 12 [1,3,10,0,0,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110351⟩, step110352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110353⟩, True.intro⟩, step110354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63490 : Forces 14 118 12 [1,3,10,0,0,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63491 : Forces 14 118 12 [1,3,10,0,0,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33192 : Forces 14 118 11 [1,3,10,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63487⟩, step63488⟩, True.intro⟩, True.intro⟩, step63489⟩, step63490⟩, True.intro⟩, step63491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63492 : Forces 14 118 12 [1,3,0,10,0,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110355 : Forces 14 118 13 [1,3,11,10,0,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step110356 : Forces 14 118 13 [1,3,11,10,12,9,8,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step149123 : Forces 14 118 14 [1,3,11,10,0,9,8,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149124 : Forces 14 118 14 [1,3,11,10,13,9,8,12,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149125 : Forces 14 118 14 [1,3,11,10,0,9,8,12,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step149126 : Forces 14 118 14 [1,3,11,10,0,9,8,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110357 : Forces 14 118 13 [1,3,11,10,0,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149125⟩, True.intro⟩, step149126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149127 : Forces 14 118 14 [1,3,11,10,0,9,8,0,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step149128 : Forces 14 118 14 [1,3,11,10,13,9,8,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149129 : Forces 14 118 14 [1,3,11,10,0,9,8,13,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step149130 : Forces 14 118 14 [1,3,11,10,0,9,8,0,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110358 : Forces 14 118 13 [1,3,11,10,0,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149128⟩, True.intro⟩, True.intro⟩, step149129⟩, True.intro⟩, True.intro⟩, step149130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110359 : Forces 14 118 13 [1,3,11,10,0,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63493 : Forces 14 118 12 [1,3,11,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110356⟩, True.intro⟩, True.intro⟩, step110357⟩, step110358⟩, True.intro⟩, step110359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110360 : Forces 14 118 13 [1,3,0,10,11,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110361 : Forces 14 118 13 [1,3,12,10,11,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step110362 : Forces 14 118 13 [1,3,0,10,11,9,8,12,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110363 : Forces 14 118 13 [1,3,0,10,11,9,8,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step110364 : Forces 14 118 13 [1,3,0,10,11,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63494 : Forces 14 118 12 [1,3,0,10,11,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110362⟩, step110363⟩, True.intro⟩, step110364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110365 : Forces 14 118 13 [1,3,0,10,0,9,8,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149131 : Forces 14 118 14 [1,3,12,10,0,9,8,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149132 : Forces 14 118 14 [1,3,12,10,13,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step149133 : Forces 14 118 14 [1,3,12,10,0,9,8,11,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149134 : Forces 14 118 14 [1,3,12,10,0,9,8,11,0,6,13,5,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step110366 : Forces 14 118 13 [1,3,12,10,0,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149133⟩, True.intro⟩, step149134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149135 : Forces 14 118 14 [1,3,0,10,12,9,8,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149136 : Forces 14 118 14 [1,3,13,10,12,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149137 : Forces 14 118 14 [1,3,0,10,12,9,8,11,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149138 : Forces 14 118 14 [1,3,0,10,12,9,8,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step110367 : Forces 14 118 13 [1,3,0,10,12,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149137⟩, True.intro⟩, step149138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149139 : Forces 14 118 14 [1,3,0,10,0,9,8,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149140 : Forces 14 118 14 [1,3,13,10,0,9,8,11,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step149141 : Forces 14 118 14 [1,3,0,10,13,9,8,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step149142 : Forces 14 118 14 [1,3,0,10,0,9,8,11,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110368 : Forces 14 118 13 [1,3,0,10,0,9,8,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149140⟩, True.intro⟩, step149141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110369 : Forces 14 118 13 [1,3,0,10,0,9,8,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63495 : Forces 14 118 12 [1,3,0,10,0,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110366⟩, True.intro⟩, step110367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110368⟩, True.intro⟩, step110369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63496 : Forces 14 118 12 [1,3,0,10,0,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63497 : Forces 14 118 12 [1,3,0,10,0,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33193 : Forces 14 118 11 [1,3,0,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63493⟩, True.intro⟩, step63494⟩, True.intro⟩, True.intro⟩, step63495⟩, step63496⟩, True.intro⟩, step63497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63498 : Forces 14 118 12 [1,3,0,0,10,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step110370 : Forces 14 118 13 [1,3,11,0,10,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110371 : Forces 14 118 13 [1,3,11,12,10,9,8,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step149143 : Forces 14 118 14 [1,3,11,0,10,9,8,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149144 : Forces 14 118 14 [1,3,11,13,10,9,8,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step149145 : Forces 14 118 14 [1,3,11,0,10,9,8,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step149146 : Forces 14 118 14 [1,3,11,0,10,9,8,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110372 : Forces 14 118 13 [1,3,11,0,10,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149145⟩, True.intro⟩, step149146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149147 : Forces 14 118 14 [1,3,11,0,10,9,8,0,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149148 : Forces 14 118 14 [1,3,11,13,10,9,8,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step183063 : Forces 14 118 17 [1,3,11,0,10,9,8,13,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183064 : Forces 14 118 17 [1,3,11,16,10,9,8,13,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183065 : Forces 14 118 17 [1,3,11,0,10,9,8,13,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step177326 : Forces 14 118 16 [1,3,11,0,10,9,8,13,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167537 : Forces 14 118 15 [1,3,11,0,10,9,8,13,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177326
  decide +kernel

theorem step149149 : Forces 14 118 14 [1,3,11,0,10,9,8,13,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167537
  decide +kernel

theorem step149150 : Forces 14 118 14 [1,3,11,0,10,9,8,0,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110373 : Forces 14 118 13 [1,3,11,0,10,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149149⟩, True.intro⟩, True.intro⟩, step149150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110374 : Forces 14 118 13 [1,3,11,0,10,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63499 : Forces 14 118 12 [1,3,11,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110372⟩, step110373⟩, True.intro⟩, step110374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110375 : Forces 14 118 13 [1,3,0,11,10,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110376 : Forces 14 118 13 [1,3,12,11,10,9,8,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step149151 : Forces 14 118 14 [1,3,0,11,10,9,8,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149152 : Forces 14 118 14 [1,3,13,11,10,9,8,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149153 : Forces 14 118 14 [1,3,0,11,10,9,8,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step149154 : Forces 14 118 14 [1,3,0,11,10,9,8,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110377 : Forces 14 118 13 [1,3,0,11,10,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149153⟩, True.intro⟩, step149154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110378 : Forces 14 118 13 [1,3,0,11,10,9,8,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step110379 : Forces 14 118 13 [1,3,0,11,10,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63500 : Forces 14 118 12 [1,3,0,11,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110377⟩, step110378⟩, True.intro⟩, step110379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63501 : Forces 14 118 12 [1,3,0,0,10,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step63502 : Forces 14 118 12 [1,3,0,0,10,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63503 : Forces 14 118 12 [1,3,0,0,10,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33194 : Forces 14 118 11 [1,3,0,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63499⟩, step63500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63501⟩, step63502⟩, True.intro⟩, step63503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63504 : Forces 14 118 12 [1,3,0,0,0,9,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110380 : Forces 14 118 13 [1,3,11,0,0,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110381 : Forces 14 118 13 [1,3,11,12,0,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149155 : Forces 14 118 14 [1,3,11,0,12,9,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149156 : Forces 14 118 14 [1,3,11,13,12,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149157 : Forces 14 118 14 [1,3,11,0,12,9,8,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step149158 : Forces 14 118 14 [1,3,11,0,12,9,8,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110382 : Forces 14 118 13 [1,3,11,0,12,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149157⟩, True.intro⟩, step149158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110383 : Forces 14 118 13 [1,3,11,0,0,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110384 : Forces 14 118 13 [1,3,11,0,0,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63505 : Forces 14 118 12 [1,3,11,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110381⟩, step110382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110383⟩, True.intro⟩, step110384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110385 : Forces 14 118 13 [1,3,0,11,0,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110386 : Forces 14 118 13 [1,3,12,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149159 : Forces 14 118 14 [1,3,0,11,12,9,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149160 : Forces 14 118 14 [1,3,13,11,12,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149161 : Forces 14 118 14 [1,3,0,11,12,9,8,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step149162 : Forces 14 118 14 [1,3,0,11,12,9,8,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110387 : Forces 14 118 13 [1,3,0,11,12,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149161⟩, True.intro⟩, step149162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110388 : Forces 14 118 13 [1,3,0,11,0,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110389 : Forces 14 118 13 [1,3,0,11,0,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63506 : Forces 14 118 12 [1,3,0,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110386⟩, True.intro⟩, step110387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110388⟩, True.intro⟩, step110389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110390 : Forces 14 118 13 [1,3,0,0,11,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149163 : Forces 14 118 14 [1,3,12,0,11,9,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149164 : Forces 14 118 14 [1,3,12,13,11,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step167538 : Forces 14 118 15 [1,3,12,0,11,9,8,10,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167539 : Forces 14 118 15 [1,3,12,14,11,9,8,10,13,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step167540 : Forces 14 118 15 [1,3,12,0,11,9,8,10,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step149165 : Forces 14 118 14 [1,3,12,0,11,9,8,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149166 : Forces 14 118 14 [1,3,12,0,11,9,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110391 : Forces 14 118 13 [1,3,12,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149165⟩, True.intro⟩, step149166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149167 : Forces 14 118 14 [1,3,0,12,11,9,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149168 : Forces 14 118 14 [1,3,13,12,11,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149169 : Forces 14 118 14 [1,3,0,12,11,9,8,10,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step149170 : Forces 14 118 14 [1,3,0,12,11,9,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110392 : Forces 14 118 13 [1,3,0,12,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149169⟩, True.intro⟩, step149170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110393 : Forces 14 118 13 [1,3,0,0,11,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110394 : Forces 14 118 13 [1,3,0,0,11,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63507 : Forces 14 118 12 [1,3,0,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110391⟩, step110392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110393⟩, True.intro⟩, step110394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63508 : Forces 14 118 12 [1,3,0,0,0,9,8,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63509 : Forces 14 118 12 [1,3,0,0,0,9,8,10,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33195 : Forces 14 118 11 [1,3,0,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63505⟩, step63506⟩, step63507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63508⟩, True.intro⟩, step63509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63510 : Forces 14 118 12 [1,3,0,0,0,9,8,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step110395 : Forces 14 118 13 [1,3,11,0,0,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step149171 : Forces 14 118 14 [1,3,11,12,0,9,8,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step149172 : Forces 14 118 14 [1,3,11,12,13,9,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149173 : Forces 14 118 14 [1,3,11,12,0,9,8,13,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step149174 : Forces 14 118 14 [1,3,11,12,0,9,8,0,10,6,13,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step110396 : Forces 14 118 13 [1,3,11,12,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149172⟩, True.intro⟩, True.intro⟩, step149173⟩, True.intro⟩, True.intro⟩, step149174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149175 : Forces 14 118 14 [1,3,11,0,12,9,8,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149176 : Forces 14 118 14 [1,3,11,13,12,9,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149177 : Forces 14 118 14 [1,3,11,0,12,9,8,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step149178 : Forces 14 118 14 [1,3,11,0,12,9,8,0,10,6,13,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step110397 : Forces 14 118 13 [1,3,11,0,12,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149177⟩, True.intro⟩, True.intro⟩, step149178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149179 : Forces 14 118 14 [1,3,11,0,0,9,8,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step149180 : Forces 14 118 14 [1,3,11,13,0,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step149181 : Forces 14 118 14 [1,3,11,0,13,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149182 : Forces 14 118 14 [1,3,11,0,0,9,8,12,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110398 : Forces 14 118 13 [1,3,11,0,0,9,8,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149180⟩, step149181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110399 : Forces 14 118 13 [1,3,11,0,0,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63511 : Forces 14 118 12 [1,3,11,0,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110396⟩, step110397⟩, True.intro⟩, True.intro⟩, step110398⟩, True.intro⟩, True.intro⟩, step110399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110400 : Forces 14 118 13 [1,3,0,11,0,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110401 : Forces 14 118 13 [1,3,12,11,0,9,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110402 : Forces 14 118 13 [1,3,0,11,12,9,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step149183 : Forces 14 118 14 [1,3,0,11,0,9,8,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149184 : Forces 14 118 14 [1,3,13,11,0,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149185 : Forces 14 118 14 [1,3,0,11,13,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149186 : Forces 14 118 14 [1,3,0,11,0,9,8,12,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110403 : Forces 14 118 13 [1,3,0,11,0,9,8,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149184⟩, True.intro⟩, step149185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110404 : Forces 14 118 13 [1,3,0,11,0,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63512 : Forces 14 118 12 [1,3,0,11,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110401⟩, True.intro⟩, step110402⟩, True.intro⟩, True.intro⟩, step110403⟩, True.intro⟩, True.intro⟩, step110404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110405 : Forces 14 118 13 [1,3,0,0,11,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110406 : Forces 14 118 13 [1,3,12,0,11,9,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110407 : Forces 14 118 13 [1,3,0,12,11,9,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step110408 : Forces 14 118 13 [1,3,0,0,11,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step110409 : Forces 14 118 13 [1,3,0,0,11,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63513 : Forces 14 118 12 [1,3,0,0,11,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110406⟩, step110407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110408⟩, True.intro⟩, True.intro⟩, step110409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110410 : Forces 14 118 13 [1,3,0,0,0,9,8,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step110411 : Forces 14 118 13 [1,3,12,0,0,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step149187 : Forces 14 118 14 [1,3,0,12,0,9,8,11,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149188 : Forces 14 118 14 [1,3,13,12,0,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149189 : Forces 14 118 14 [1,3,0,12,13,9,8,11,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149190 : Forces 14 118 14 [1,3,0,12,0,9,8,11,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step110412 : Forces 14 118 13 [1,3,0,12,0,9,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149188⟩, True.intro⟩, step149189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110413 : Forces 14 118 13 [1,3,0,0,12,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110414 : Forces 14 118 13 [1,3,0,0,0,9,8,11,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63514 : Forces 14 118 12 [1,3,0,0,0,9,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110411⟩, step110412⟩, step110413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63515 : Forces 14 118 12 [1,3,0,0,0,9,8,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33196 : Forces 14 118 11 [1,3,0,0,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63511⟩, step63512⟩, step63513⟩, True.intro⟩, True.intro⟩, step63514⟩, True.intro⟩, True.intro⟩, step63515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33197 : Forces 14 118 11 [1,3,0,0,0,9,8,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17620 : Forces 14 118 10 [1,3,0,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33192⟩, step33193⟩, step33194⟩, True.intro⟩, True.intro⟩, step33195⟩, step33196⟩, True.intro⟩, step33197⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
