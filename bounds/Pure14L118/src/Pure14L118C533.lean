import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33149 : Forces 14 118 11 [1,3,0,0,0,8,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step63336 : Forces 14 118 12 [1,3,10,0,0,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step110032 : Forces 14 118 13 [1,3,10,11,0,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step110033 : Forces 14 118 13 [1,3,10,11,12,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step110034 : Forces 14 118 13 [1,3,10,11,0,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step177250 : Forces 14 118 16 [1,3,10,11,0,8,9,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step183029 : Forces 14 118 17 [1,3,10,11,15,8,9,0,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183030 : Forces 14 118 17 [1,3,10,11,15,8,9,16,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step183031 : Forces 14 118 17 [1,3,10,11,15,8,9,0,12,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177251 : Forces 14 118 16 [1,3,10,11,15,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183030⟩, True.intro⟩, True.intro⟩, step183031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177252 : Forces 14 118 16 [1,3,10,11,0,8,9,15,12,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step177253 : Forces 14 118 16 [1,3,10,11,0,8,9,0,12,6,15,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step167472 : Forces 14 118 15 [1,3,10,11,0,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177251⟩, True.intro⟩, True.intro⟩, step177252⟩, True.intro⟩, True.intro⟩, step177253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148867 : Forces 14 118 14 [1,3,10,11,0,8,9,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167472
  decide +kernel

theorem step110035 : Forces 14 118 13 [1,3,10,11,0,8,9,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148867
  decide +kernel

theorem step110036 : Forces 14 118 13 [1,3,10,11,0,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63337 : Forces 14 118 12 [1,3,10,11,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110033⟩, True.intro⟩, True.intro⟩, step110034⟩, step110035⟩, True.intro⟩, step110036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110037 : Forces 14 118 13 [1,3,10,0,11,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110038 : Forces 14 118 13 [1,3,10,12,11,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177254 : Forces 14 118 16 [1,3,10,0,11,8,9,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177255 : Forces 14 118 16 [1,3,10,15,11,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step177256 : Forces 14 118 16 [1,3,10,0,11,8,9,12,15,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177257 : Forces 14 118 16 [1,3,10,0,11,8,9,12,0,6,15,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step167473 : Forces 14 118 15 [1,3,10,0,11,8,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177256⟩, True.intro⟩, step177257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148868 : Forces 14 118 14 [1,3,10,0,11,8,9,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167473
  decide +kernel

theorem step110039 : Forces 14 118 13 [1,3,10,0,11,8,9,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148868
  decide +kernel

theorem step110040 : Forces 14 118 13 [1,3,10,0,11,8,9,0,12,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step110041 : Forces 14 118 13 [1,3,10,0,11,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63338 : Forces 14 118 12 [1,3,10,0,11,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110039⟩, step110040⟩, True.intro⟩, step110041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110042 : Forces 14 118 13 [1,3,10,0,0,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110043 : Forces 14 118 13 [1,3,10,12,0,8,9,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step110044 : Forces 14 118 13 [1,3,10,0,12,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177258 : Forces 14 118 16 [1,3,10,0,0,8,9,11,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step177259 : Forces 14 118 16 [1,3,10,15,0,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step177260 : Forces 14 118 16 [1,3,10,0,15,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step177261 : Forces 14 118 16 [1,3,10,0,0,8,9,11,12,6,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step167474 : Forces 14 118 15 [1,3,10,0,0,8,9,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177259⟩, step177260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148869 : Forces 14 118 14 [1,3,10,0,0,8,9,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167474
  decide +kernel

theorem step110045 : Forces 14 118 13 [1,3,10,0,0,8,9,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148869
  decide +kernel

theorem step110046 : Forces 14 118 13 [1,3,10,0,0,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63339 : Forces 14 118 12 [1,3,10,0,0,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110043⟩, step110044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110045⟩, True.intro⟩, step110046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63340 : Forces 14 118 12 [1,3,10,0,0,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63341 : Forces 14 118 12 [1,3,10,0,0,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33150 : Forces 14 118 11 [1,3,10,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63337⟩, step63338⟩, True.intro⟩, True.intro⟩, step63339⟩, step63340⟩, True.intro⟩, step63341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63342 : Forces 14 118 12 [1,3,0,10,0,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110047 : Forces 14 118 13 [1,3,11,10,0,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step110048 : Forces 14 118 13 [1,3,11,10,12,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step110049 : Forces 14 118 13 [1,3,11,10,0,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step148870 : Forces 14 118 14 [1,3,11,10,0,8,9,0,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148871 : Forces 14 118 14 [1,3,11,10,13,8,9,0,12,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step148872 : Forces 14 118 14 [1,3,11,10,0,8,9,13,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step148873 : Forces 14 118 14 [1,3,11,10,0,8,9,0,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110050 : Forces 14 118 13 [1,3,11,10,0,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148871⟩, True.intro⟩, True.intro⟩, step148872⟩, True.intro⟩, True.intro⟩, step148873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110051 : Forces 14 118 13 [1,3,11,10,0,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63343 : Forces 14 118 12 [1,3,11,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110048⟩, True.intro⟩, True.intro⟩, step110049⟩, step110050⟩, True.intro⟩, step110051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110052 : Forces 14 118 13 [1,3,0,10,11,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110053 : Forces 14 118 13 [1,3,12,10,11,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step110054 : Forces 14 118 13 [1,3,0,10,11,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148874 : Forces 14 118 14 [1,3,0,10,11,8,9,0,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148875 : Forces 14 118 14 [1,3,13,10,11,8,9,0,12,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step167475 : Forces 14 118 15 [1,3,0,10,11,8,9,13,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167476 : Forces 14 118 15 [1,3,14,10,11,8,9,13,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167477 : Forces 14 118 15 [1,3,0,10,11,8,9,13,12,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step148876 : Forces 14 118 14 [1,3,0,10,11,8,9,13,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148877 : Forces 14 118 14 [1,3,0,10,11,8,9,0,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110055 : Forces 14 118 13 [1,3,0,10,11,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148876⟩, True.intro⟩, True.intro⟩, step148877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110056 : Forces 14 118 13 [1,3,0,10,11,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63344 : Forces 14 118 12 [1,3,0,10,11,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110054⟩, step110055⟩, True.intro⟩, step110056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110057 : Forces 14 118 13 [1,3,0,10,0,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step148878 : Forces 14 118 14 [1,3,12,10,0,8,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step148879 : Forces 14 118 14 [1,3,12,10,13,8,9,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step167478 : Forces 14 118 15 [1,3,12,10,0,8,9,11,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167479 : Forces 14 118 15 [1,3,12,10,14,8,9,11,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step167480 : Forces 14 118 15 [1,3,12,10,0,8,9,11,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step148880 : Forces 14 118 14 [1,3,12,10,0,8,9,11,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148881 : Forces 14 118 14 [1,3,12,10,0,8,9,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110058 : Forces 14 118 13 [1,3,12,10,0,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148880⟩, True.intro⟩, step148881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110059 : Forces 14 118 13 [1,3,0,10,12,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step148882 : Forces 14 118 14 [1,3,0,10,0,8,9,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148883 : Forces 14 118 14 [1,3,13,10,0,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step148884 : Forces 14 118 14 [1,3,0,10,13,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step148885 : Forces 14 118 14 [1,3,0,10,0,8,9,11,12,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110060 : Forces 14 118 13 [1,3,0,10,0,8,9,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148883⟩, True.intro⟩, step148884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110061 : Forces 14 118 13 [1,3,0,10,0,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63345 : Forces 14 118 12 [1,3,0,10,0,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110058⟩, True.intro⟩, step110059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110060⟩, True.intro⟩, step110061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63346 : Forces 14 118 12 [1,3,0,10,0,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63347 : Forces 14 118 12 [1,3,0,10,0,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33151 : Forces 14 118 11 [1,3,0,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63343⟩, True.intro⟩, step63344⟩, True.intro⟩, True.intro⟩, step63345⟩, step63346⟩, True.intro⟩, step63347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63348 : Forces 14 118 12 [1,3,0,0,10,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step110062 : Forces 14 118 13 [1,3,11,0,10,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110063 : Forces 14 118 13 [1,3,11,12,10,8,9,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148886 : Forces 14 118 14 [1,3,11,0,10,8,9,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148887 : Forces 14 118 14 [1,3,11,13,10,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step183032 : Forces 14 118 17 [1,3,11,0,10,8,9,12,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183033 : Forces 14 118 17 [1,3,11,16,10,8,9,12,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183034 : Forces 14 118 17 [1,3,11,0,10,8,9,12,13,6,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step177262 : Forces 14 118 16 [1,3,11,0,10,8,9,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step183032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167481 : Forces 14 118 15 [1,3,11,0,10,8,9,12,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177262
  decide +kernel

theorem step148888 : Forces 14 118 14 [1,3,11,0,10,8,9,12,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167481
  decide +kernel

theorem step148889 : Forces 14 118 14 [1,3,11,0,10,8,9,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step110064 : Forces 14 118 13 [1,3,11,0,10,8,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148888⟩, True.intro⟩, step148889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110065 : Forces 14 118 13 [1,3,11,0,10,8,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110066 : Forces 14 118 13 [1,3,11,0,10,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63349 : Forces 14 118 12 [1,3,11,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110064⟩, step110065⟩, True.intro⟩, step110066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110067 : Forces 14 118 13 [1,3,0,11,10,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110068 : Forces 14 118 13 [1,3,12,11,10,8,9,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step110069 : Forces 14 118 13 [1,3,0,11,10,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step110070 : Forces 14 118 13 [1,3,0,11,10,8,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110071 : Forces 14 118 13 [1,3,0,11,10,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63350 : Forces 14 118 12 [1,3,0,11,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110069⟩, step110070⟩, True.intro⟩, step110071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110072 : Forces 14 118 13 [1,3,0,0,10,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148890 : Forces 14 118 14 [1,3,12,0,10,8,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148891 : Forces 14 118 14 [1,3,12,13,10,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step167482 : Forces 14 118 15 [1,3,12,0,10,8,9,11,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167483 : Forces 14 118 15 [1,3,12,14,10,8,9,11,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step167484 : Forces 14 118 15 [1,3,12,0,10,8,9,11,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step148892 : Forces 14 118 14 [1,3,12,0,10,8,9,11,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148893 : Forces 14 118 14 [1,3,12,0,10,8,9,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110073 : Forces 14 118 13 [1,3,12,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148892⟩, True.intro⟩, step148893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148894 : Forces 14 118 14 [1,3,0,12,10,8,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148895 : Forces 14 118 14 [1,3,13,12,10,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step148896 : Forces 14 118 14 [1,3,0,12,10,8,9,11,13,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step148897 : Forces 14 118 14 [1,3,0,12,10,8,9,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110074 : Forces 14 118 13 [1,3,0,12,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148896⟩, True.intro⟩, step148897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110075 : Forces 14 118 13 [1,3,0,0,10,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110076 : Forces 14 118 13 [1,3,0,0,10,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63351 : Forces 14 118 12 [1,3,0,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110073⟩, step110074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110075⟩, True.intro⟩, step110076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63352 : Forces 14 118 12 [1,3,0,0,10,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63353 : Forces 14 118 12 [1,3,0,0,10,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33152 : Forces 14 118 11 [1,3,0,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63349⟩, step63350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63351⟩, step63352⟩, True.intro⟩, step63353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63354 : Forces 14 118 12 [1,3,0,0,0,8,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110077 : Forces 14 118 13 [1,3,11,0,0,8,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110078 : Forces 14 118 13 [1,3,11,12,0,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step148898 : Forces 14 118 14 [1,3,11,0,12,8,9,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148899 : Forces 14 118 14 [1,3,11,13,12,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step148900 : Forces 14 118 14 [1,3,11,0,12,8,9,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148901 : Forces 14 118 14 [1,3,11,0,12,8,9,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110079 : Forces 14 118 13 [1,3,11,0,12,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148900⟩, True.intro⟩, step148901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148902 : Forces 14 118 14 [1,3,11,0,0,8,9,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step148903 : Forces 14 118 14 [1,3,11,13,0,8,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step183035 : Forces 14 118 17 [1,3,11,0,13,8,9,10,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183036 : Forces 14 118 17 [1,3,11,16,13,8,9,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 6 10 37 ?_
  decide +kernel

theorem step183037 : Forces 14 118 17 [1,3,11,0,13,8,9,10,12,6,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step177263 : Forces 14 118 16 [1,3,11,0,13,8,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167485 : Forces 14 118 15 [1,3,11,0,13,8,9,10,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177263
  decide +kernel

theorem step148904 : Forces 14 118 14 [1,3,11,0,13,8,9,10,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167485
  decide +kernel

theorem step148905 : Forces 14 118 14 [1,3,11,0,0,8,9,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110080 : Forces 14 118 13 [1,3,11,0,0,8,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148903⟩, step148904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110081 : Forces 14 118 13 [1,3,11,0,0,8,9,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63355 : Forces 14 118 12 [1,3,11,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110078⟩, step110079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110080⟩, True.intro⟩, step110081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110082 : Forces 14 118 13 [1,3,0,11,0,8,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110083 : Forces 14 118 13 [1,3,12,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step148906 : Forces 14 118 14 [1,3,0,11,12,8,9,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148907 : Forces 14 118 14 [1,3,13,11,12,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step148908 : Forces 14 118 14 [1,3,0,11,12,8,9,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148909 : Forces 14 118 14 [1,3,0,11,12,8,9,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110084 : Forces 14 118 13 [1,3,0,11,12,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148908⟩, True.intro⟩, step148909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148910 : Forces 14 118 14 [1,3,0,11,0,8,9,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148911 : Forces 14 118 14 [1,3,13,11,0,8,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step167486 : Forces 14 118 15 [1,3,0,11,13,8,9,10,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167487 : Forces 14 118 15 [1,3,14,11,13,8,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167488 : Forces 14 118 15 [1,3,0,11,13,8,9,10,12,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step148912 : Forces 14 118 14 [1,3,0,11,13,8,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148913 : Forces 14 118 14 [1,3,0,11,0,8,9,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110085 : Forces 14 118 13 [1,3,0,11,0,8,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148911⟩, True.intro⟩, step148912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110086 : Forces 14 118 13 [1,3,0,11,0,8,9,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63356 : Forces 14 118 12 [1,3,0,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110083⟩, True.intro⟩, step110084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110085⟩, True.intro⟩, step110086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63357 : Forces 14 118 12 [1,3,0,0,11,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step63358 : Forces 14 118 12 [1,3,0,0,0,8,9,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63359 : Forces 14 118 12 [1,3,0,0,0,8,9,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step33153 : Forces 14 118 11 [1,3,0,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63355⟩, step63356⟩, step63357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63358⟩, True.intro⟩, step63359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63360 : Forces 14 118 12 [1,3,0,0,0,8,9,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step110087 : Forces 14 118 13 [1,3,11,0,0,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step148914 : Forces 14 118 14 [1,3,11,12,0,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148915 : Forces 14 118 14 [1,3,11,12,13,8,9,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148916 : Forces 14 118 14 [1,3,11,12,0,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step148917 : Forces 14 118 14 [1,3,11,12,0,8,9,0,10,6,13,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step110088 : Forces 14 118 13 [1,3,11,12,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148915⟩, True.intro⟩, True.intro⟩, step148916⟩, True.intro⟩, True.intro⟩, step148917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148918 : Forces 14 118 14 [1,3,11,0,12,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148919 : Forces 14 118 14 [1,3,11,13,12,8,9,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148920 : Forces 14 118 14 [1,3,11,0,12,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148921 : Forces 14 118 14 [1,3,11,0,12,8,9,0,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110089 : Forces 14 118 13 [1,3,11,0,12,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148920⟩, True.intro⟩, True.intro⟩, step148921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148922 : Forces 14 118 14 [1,3,11,0,0,8,9,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step148923 : Forces 14 118 14 [1,3,11,13,0,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step148924 : Forces 14 118 14 [1,3,11,0,13,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148925 : Forces 14 118 14 [1,3,11,0,0,8,9,12,10,6,13,5,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step110090 : Forces 14 118 13 [1,3,11,0,0,8,9,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148923⟩, step148924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110091 : Forces 14 118 13 [1,3,11,0,0,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63361 : Forces 14 118 12 [1,3,11,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110088⟩, step110089⟩, True.intro⟩, True.intro⟩, step110090⟩, True.intro⟩, True.intro⟩, step110091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110092 : Forces 14 118 13 [1,3,0,11,0,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110093 : Forces 14 118 13 [1,3,12,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148926 : Forces 14 118 14 [1,3,0,11,12,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148927 : Forces 14 118 14 [1,3,13,11,12,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148928 : Forces 14 118 14 [1,3,0,11,12,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148929 : Forces 14 118 14 [1,3,0,11,12,8,9,0,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110094 : Forces 14 118 13 [1,3,0,11,12,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148928⟩, True.intro⟩, True.intro⟩, step148929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148930 : Forces 14 118 14 [1,3,0,11,0,8,9,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148931 : Forces 14 118 14 [1,3,13,11,0,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148932 : Forces 14 118 14 [1,3,0,11,13,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148933 : Forces 14 118 14 [1,3,0,11,0,8,9,12,10,6,13,5,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step110095 : Forces 14 118 13 [1,3,0,11,0,8,9,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148931⟩, True.intro⟩, step148932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110096 : Forces 14 118 13 [1,3,0,11,0,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63362 : Forces 14 118 12 [1,3,0,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110093⟩, True.intro⟩, step110094⟩, True.intro⟩, True.intro⟩, step110095⟩, True.intro⟩, True.intro⟩, step110096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110097 : Forces 14 118 13 [1,3,0,0,11,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110098 : Forces 14 118 13 [1,3,12,0,11,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148934 : Forces 14 118 14 [1,3,0,12,11,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148935 : Forces 14 118 14 [1,3,13,12,11,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148936 : Forces 14 118 14 [1,3,0,12,11,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step148937 : Forces 14 118 14 [1,3,0,12,11,8,9,0,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step110099 : Forces 14 118 13 [1,3,0,12,11,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148936⟩, True.intro⟩, True.intro⟩, step148937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110100 : Forces 14 118 13 [1,3,0,0,11,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step110101 : Forces 14 118 13 [1,3,0,0,11,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63363 : Forces 14 118 12 [1,3,0,0,11,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110098⟩, step110099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110100⟩, True.intro⟩, True.intro⟩, step110101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110102 : Forces 14 118 13 [1,3,0,0,0,8,9,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step110103 : Forces 14 118 13 [1,3,12,0,0,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148938 : Forces 14 118 14 [1,3,0,12,0,8,9,11,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148939 : Forces 14 118 14 [1,3,13,12,0,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148940 : Forces 14 118 14 [1,3,0,12,13,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148941 : Forces 14 118 14 [1,3,0,12,0,8,9,11,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110104 : Forces 14 118 13 [1,3,0,12,0,8,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148939⟩, True.intro⟩, step148940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110105 : Forces 14 118 13 [1,3,0,0,12,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110106 : Forces 14 118 13 [1,3,0,0,0,8,9,11,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step63364 : Forces 14 118 12 [1,3,0,0,0,8,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110103⟩, step110104⟩, step110105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63365 : Forces 14 118 12 [1,3,0,0,0,8,9,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33154 : Forces 14 118 11 [1,3,0,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63361⟩, step63362⟩, step63363⟩, True.intro⟩, True.intro⟩, step63364⟩, True.intro⟩, True.intro⟩, step63365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33155 : Forces 14 118 11 [1,3,0,0,0,8,9,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17612 : Forces 14 118 10 [1,3,0,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33150⟩, step33151⟩, step33152⟩, True.intro⟩, True.intro⟩, step33153⟩, step33154⟩, True.intro⟩, step33155⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
