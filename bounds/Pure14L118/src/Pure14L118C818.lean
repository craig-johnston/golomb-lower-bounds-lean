import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38520 : Forces 14 118 11 [1,6,0,0,0,4,8,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step73077 : Forces 14 118 12 [1,6,10,0,0,4,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step154164 : Forces 14 118 14 [1,6,10,11,0,4,8,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step154165 : Forces 14 118 14 [1,6,10,11,13,4,8,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154166 : Forces 14 118 14 [1,6,10,11,0,4,8,13,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170347 : Forces 14 118 15 [1,6,10,11,0,4,8,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170348 : Forces 14 118 15 [1,6,10,11,14,4,8,0,13,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step170349 : Forces 14 118 15 [1,6,10,11,0,4,8,14,13,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170350 : Forces 14 118 15 [1,6,10,11,0,4,8,0,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154167 : Forces 14 118 14 [1,6,10,11,0,4,8,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170348⟩, True.intro⟩, True.intro⟩, step170349⟩, True.intro⟩, True.intro⟩, step170350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154168 : Forces 14 118 14 [1,6,10,11,0,4,8,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120126 : Forces 14 118 13 [1,6,10,11,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154165⟩, True.intro⟩, True.intro⟩, step154166⟩, step154167⟩, True.intro⟩, step154168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73078 : Forces 14 118 12 [1,6,10,11,0,4,8,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120126
  decide +kernel

theorem step73079 : Forces 14 118 12 [1,6,10,0,11,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step154169 : Forces 14 118 14 [1,6,10,0,0,4,8,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154170 : Forces 14 118 14 [1,6,10,13,0,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step154171 : Forces 14 118 14 [1,6,10,0,13,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step170351 : Forces 14 118 15 [1,6,10,0,0,4,8,11,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170352 : Forces 14 118 15 [1,6,10,14,0,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step178995 : Forces 14 118 16 [1,6,10,0,14,4,8,11,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178996 : Forces 14 118 16 [1,6,10,15,14,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step178997 : Forces 14 118 16 [1,6,10,0,14,4,8,11,13,9,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step170353 : Forces 14 118 15 [1,6,10,0,14,4,8,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step178995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170354 : Forces 14 118 15 [1,6,10,0,0,4,8,11,13,9,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step154172 : Forces 14 118 14 [1,6,10,0,0,4,8,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170352⟩, step170353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154173 : Forces 14 118 14 [1,6,10,0,0,4,8,11,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120127 : Forces 14 118 13 [1,6,10,0,0,4,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154170⟩, step154171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154172⟩, True.intro⟩, step154173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73080 : Forces 14 118 12 [1,6,10,0,0,4,8,11,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120127
  decide +kernel

theorem step154174 : Forces 14 118 14 [1,6,10,0,0,4,8,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170355 : Forces 14 118 15 [1,6,10,13,0,4,8,0,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170356 : Forces 14 118 15 [1,6,10,13,14,4,8,0,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step178998 : Forces 14 118 16 [1,6,10,13,0,4,8,14,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step178999 : Forces 14 118 16 [1,6,10,13,15,4,8,14,11,9,0,3,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step179000 : Forces 14 118 16 [1,6,10,13,0,4,8,14,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170357 : Forces 14 118 15 [1,6,10,13,0,4,8,14,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step178998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170358 : Forces 14 118 15 [1,6,10,13,0,4,8,0,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154175 : Forces 14 118 14 [1,6,10,13,0,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170356⟩, True.intro⟩, True.intro⟩, step170357⟩, True.intro⟩, True.intro⟩, step170358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154176 : Forces 14 118 14 [1,6,10,0,13,4,8,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step170359 : Forces 14 118 15 [1,6,10,0,0,4,8,13,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170360 : Forces 14 118 15 [1,6,10,14,0,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step179001 : Forces 14 118 16 [1,6,10,0,14,4,8,13,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179002 : Forces 14 118 16 [1,6,10,15,14,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step179003 : Forces 14 118 16 [1,6,10,0,14,4,8,13,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170361 : Forces 14 118 15 [1,6,10,0,14,4,8,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170362 : Forces 14 118 15 [1,6,10,0,0,4,8,13,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154177 : Forces 14 118 14 [1,6,10,0,0,4,8,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170360⟩, step170361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154178 : Forces 14 118 14 [1,6,10,0,0,4,8,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120128 : Forces 14 118 13 [1,6,10,0,0,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154175⟩, step154176⟩, True.intro⟩, True.intro⟩, step154177⟩, True.intro⟩, True.intro⟩, step154178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73081 : Forces 14 118 12 [1,6,10,0,0,4,8,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120128
  decide +kernel

theorem step73082 : Forces 14 118 12 [1,6,10,0,0,4,8,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38521 : Forces 14 118 11 [1,6,10,0,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73078⟩, step73079⟩, True.intro⟩, True.intro⟩, step73080⟩, step73081⟩, True.intro⟩, step73082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73083 : Forces 14 118 12 [1,6,0,10,0,4,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154179 : Forces 14 118 14 [1,6,11,10,0,4,8,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step154180 : Forces 14 118 14 [1,6,11,10,13,4,8,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154181 : Forces 14 118 14 [1,6,11,10,0,4,8,13,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170363 : Forces 14 118 15 [1,6,11,10,0,4,8,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170364 : Forces 14 118 15 [1,6,11,10,14,4,8,0,13,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170365 : Forces 14 118 15 [1,6,11,10,0,4,8,14,13,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170366 : Forces 14 118 15 [1,6,11,10,0,4,8,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154182 : Forces 14 118 14 [1,6,11,10,0,4,8,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170364⟩, True.intro⟩, True.intro⟩, step170365⟩, True.intro⟩, True.intro⟩, step170366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154183 : Forces 14 118 14 [1,6,11,10,0,4,8,0,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120129 : Forces 14 118 13 [1,6,11,10,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154180⟩, True.intro⟩, True.intro⟩, step154181⟩, step154182⟩, True.intro⟩, step154183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73084 : Forces 14 118 12 [1,6,11,10,0,4,8,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120129
  decide +kernel

theorem step73085 : Forces 14 118 12 [1,6,0,10,11,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step154184 : Forces 14 118 14 [1,6,0,10,0,4,8,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step154185 : Forces 14 118 14 [1,6,13,10,0,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step154186 : Forces 14 118 14 [1,6,0,10,13,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step170367 : Forces 14 118 15 [1,6,0,10,0,4,8,11,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170368 : Forces 14 118 15 [1,6,14,10,0,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step170369 : Forces 14 118 15 [1,6,0,10,14,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step170370 : Forces 14 118 15 [1,6,0,10,0,4,8,11,13,9,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step154187 : Forces 14 118 14 [1,6,0,10,0,4,8,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170368⟩, True.intro⟩, step170369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154188 : Forces 14 118 14 [1,6,0,10,0,4,8,11,0,9,13,3,2] [] Required := by
  refine priced 5000 [(185,p 0x6ca4a0524e252622394824418820c2),(463,p 0x2a525025271e314824418820c2),(278,p 0x1525281e314824318818c2)] ?_
  decide +kernel

theorem step120130 : Forces 14 118 13 [1,6,0,10,0,4,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154185⟩, True.intro⟩, step154186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154187⟩, True.intro⟩, step154188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73086 : Forces 14 118 12 [1,6,0,10,0,4,8,11,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120130
  decide +kernel

theorem step154189 : Forces 14 118 14 [1,6,0,10,0,4,8,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154190 : Forces 14 118 14 [1,6,13,10,0,4,8,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154191 : Forces 14 118 14 [1,6,0,10,13,4,8,0,11,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step170371 : Forces 14 118 15 [1,6,0,10,0,4,8,13,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170372 : Forces 14 118 15 [1,6,14,10,0,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step170373 : Forces 14 118 15 [1,6,0,10,14,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step170374 : Forces 14 118 15 [1,6,0,10,0,4,8,13,11,9,14,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step154192 : Forces 14 118 14 [1,6,0,10,0,4,8,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170372⟩, True.intro⟩, step170373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154193 : Forces 14 118 14 [1,6,0,10,0,4,8,0,11,9,13,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120131 : Forces 14 118 13 [1,6,0,10,0,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154190⟩, True.intro⟩, step154191⟩, True.intro⟩, True.intro⟩, step154192⟩, True.intro⟩, True.intro⟩, step154193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73087 : Forces 14 118 12 [1,6,0,10,0,4,8,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120131
  decide +kernel

theorem step73088 : Forces 14 118 12 [1,6,0,10,0,4,8,0,0,9,11,3,2] [] Required := by
  refine priced 10002 [(208,p 0xdaa520e250622394824418820c2),(625,p 0xcaa4a0e21061e394824418820c2),(209,p 0xaaa4a0e21061e314824418820c2),(625,p 0xaa6420e21061e314824418820c2),(625,p 0x4c8420294a)] ?_
  decide +kernel

theorem step38522 : Forces 14 118 11 [1,6,0,10,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73084⟩, True.intro⟩, step73085⟩, True.intro⟩, True.intro⟩, step73086⟩, step73087⟩, True.intro⟩, step73088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73089 : Forces 14 118 12 [1,6,0,0,10,4,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step154194 : Forces 14 118 14 [1,6,11,0,10,4,8,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step154195 : Forces 14 118 14 [1,6,11,13,10,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step179004 : Forces 14 118 16 [1,6,11,0,10,4,8,13,0,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179005 : Forces 14 118 16 [1,6,11,15,10,4,8,13,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step184024 : Forces 14 118 17 [1,6,11,0,10,4,8,13,15,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184025 : Forces 14 118 17 [1,6,11,16,10,4,8,13,15,9,0,3,2] [] Required := by
  refine collision 2 5 7 10 37 ?_
  decide +kernel

theorem step184026 : Forces 14 118 17 [1,6,11,0,10,4,8,13,15,9,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step179006 : Forces 14 118 16 [1,6,11,0,10,4,8,13,15,9,0,3,2] [] Required := by
  refine splitGap ?_ step184024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179007 : Forces 14 118 16 [1,6,11,0,10,4,8,13,0,9,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170375 : Forces 14 118 15 [1,6,11,0,10,4,8,13,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step179004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179006⟩, True.intro⟩, step179007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154196 : Forces 14 118 14 [1,6,11,0,10,4,8,13,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170375
  decide +kernel

theorem step154197 : Forces 14 118 14 [1,6,11,0,10,4,8,0,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step154198 : Forces 14 118 14 [1,6,11,0,10,4,8,0,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120132 : Forces 14 118 13 [1,6,11,0,10,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154196⟩, step154197⟩, True.intro⟩, step154198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73090 : Forces 14 118 12 [1,6,11,0,10,4,8,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120132
  decide +kernel

theorem step73091 : Forces 14 118 12 [1,6,0,11,10,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step154199 : Forces 14 118 14 [1,6,0,0,10,4,8,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step154200 : Forces 14 118 14 [1,6,13,0,10,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step154201 : Forces 14 118 14 [1,6,0,13,10,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step154202 : Forces 14 118 14 [1,6,0,0,10,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step154203 : Forces 14 118 14 [1,6,0,0,10,4,8,11,0,9,13,3,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step120133 : Forces 14 118 13 [1,6,0,0,10,4,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154200⟩, step154201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154202⟩, True.intro⟩, step154203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73092 : Forces 14 118 12 [1,6,0,0,10,4,8,11,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120133
  decide +kernel

theorem step154204 : Forces 14 118 14 [1,6,0,0,10,4,8,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154205 : Forces 14 118 14 [1,6,13,0,10,4,8,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154206 : Forces 14 118 14 [1,6,0,13,10,4,8,0,11,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154207 : Forces 14 118 14 [1,6,0,0,10,4,8,13,11,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab48f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step154208 : Forces 14 118 14 [1,6,0,0,10,4,8,0,11,9,13,3,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step120134 : Forces 14 118 13 [1,6,0,0,10,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154205⟩, step154206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154207⟩, True.intro⟩, True.intro⟩, step154208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73093 : Forces 14 118 12 [1,6,0,0,10,4,8,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120134
  decide +kernel

theorem step73094 : Forces 14 118 12 [1,6,0,0,10,4,8,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38523 : Forces 14 118 11 [1,6,0,0,10,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73090⟩, step73091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73092⟩, step73093⟩, True.intro⟩, step73094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38524 : Forces 14 118 11 [1,6,0,0,0,4,8,10,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step73095 : Forces 14 118 12 [1,6,0,0,0,4,8,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step154209 : Forces 14 118 14 [1,6,11,0,0,4,8,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170376 : Forces 14 118 15 [1,6,11,13,0,4,8,0,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170377 : Forces 14 118 15 [1,6,11,13,14,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170378 : Forces 14 118 15 [1,6,11,13,0,4,8,14,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step170379 : Forces 14 118 15 [1,6,11,13,0,4,8,0,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154210 : Forces 14 118 14 [1,6,11,13,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step170376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170377⟩, True.intro⟩, True.intro⟩, step170378⟩, True.intro⟩, True.intro⟩, step170379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154211 : Forces 14 118 14 [1,6,11,0,13,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step170380 : Forces 14 118 15 [1,6,11,0,0,4,8,13,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170381 : Forces 14 118 15 [1,6,11,14,0,4,8,13,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step170382 : Forces 14 118 15 [1,6,11,0,14,4,8,13,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170383 : Forces 14 118 15 [1,6,11,0,0,4,8,13,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154212 : Forces 14 118 14 [1,6,11,0,0,4,8,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step170380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170381⟩, step170382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154213 : Forces 14 118 14 [1,6,11,0,0,4,8,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120135 : Forces 14 118 13 [1,6,11,0,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154210⟩, step154211⟩, True.intro⟩, True.intro⟩, step154212⟩, True.intro⟩, True.intro⟩, step154213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73096 : Forces 14 118 12 [1,6,11,0,0,4,8,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120135
  decide +kernel

theorem step154214 : Forces 14 118 14 [1,6,0,11,0,4,8,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154215 : Forces 14 118 14 [1,6,13,11,0,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154216 : Forces 14 118 14 [1,6,0,11,13,4,8,0,10,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154217 : Forces 14 118 14 [1,6,0,11,0,4,8,13,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step154218 : Forces 14 118 14 [1,6,0,11,0,4,8,0,10,9,13,3,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step120136 : Forces 14 118 13 [1,6,0,11,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154215⟩, True.intro⟩, step154216⟩, True.intro⟩, True.intro⟩, step154217⟩, True.intro⟩, True.intro⟩, step154218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73097 : Forces 14 118 12 [1,6,0,11,0,4,8,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120136
  decide +kernel

theorem step154219 : Forces 14 118 14 [1,6,0,0,11,4,8,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154220 : Forces 14 118 14 [1,6,13,0,11,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154221 : Forces 14 118 14 [1,6,0,13,11,4,8,0,10,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154222 : Forces 14 118 14 [1,6,0,0,11,4,8,13,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step154223 : Forces 14 118 14 [1,6,0,0,11,4,8,0,10,9,13,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x13210710830d24318818c2),(1428,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step120137 : Forces 14 118 13 [1,6,0,0,11,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154220⟩, step154221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154222⟩, True.intro⟩, True.intro⟩, step154223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73098 : Forces 14 118 12 [1,6,0,0,11,4,8,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120137
  decide +kernel

theorem step73099 : Forces 14 118 12 [1,6,0,0,0,4,8,11,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73100 : Forces 14 118 12 [1,6,0,0,0,4,8,0,10,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step38525 : Forces 14 118 11 [1,6,0,0,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step73095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73096⟩, step73097⟩, step73098⟩, True.intro⟩, True.intro⟩, step73099⟩, True.intro⟩, True.intro⟩, step73100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38526 : Forces 14 118 11 [1,6,0,0,0,4,8,0,0,9,10,3,2] [] Required := by
  refine priced 10000 [(550,p 0x1b54941c4a0c44f24418820c2),(826,p 0x1554941c420c3cd24418820c2),(92,p 0xaa6420e3cb24318818c2),(275,p 0x2a42103cb24318818c2),(92,p 0x2642103491c318818c2)] ?_
  decide +kernel

theorem step20727 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38521⟩, step38522⟩, step38523⟩, True.intro⟩, True.intro⟩, step38524⟩, step38525⟩, True.intro⟩, step38526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20728 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step20729 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step38527 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step73101 : Forces 14 118 12 [1,6,9,10,0,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step73102 : Forces 14 118 12 [1,6,9,10,11,4,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73103 : Forces 14 118 12 [1,6,9,10,0,4,11,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step73104 : Forces 14 118 12 [1,6,9,10,0,4,0,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step120138 : Forces 14 118 13 [1,6,9,10,0,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120139 : Forces 14 118 13 [1,6,9,10,12,4,0,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120140 : Forces 14 118 13 [1,6,9,10,0,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154224 : Forces 14 118 14 [1,6,9,10,0,4,0,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154225 : Forces 14 118 14 [1,6,9,10,13,4,0,8,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step154226 : Forces 14 118 14 [1,6,9,10,0,4,13,8,12,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step154227 : Forces 14 118 14 [1,6,9,10,0,4,0,8,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120141 : Forces 14 118 13 [1,6,9,10,0,4,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154225⟩, True.intro⟩, step154226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120142 : Forces 14 118 13 [1,6,9,10,0,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73105 : Forces 14 118 12 [1,6,9,10,0,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step120138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120139⟩, True.intro⟩, step120140⟩, True.intro⟩, step120141⟩, True.intro⟩, step120142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73106 : Forces 14 118 12 [1,6,9,10,0,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38528 : Forces 14 118 11 [1,6,9,10,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73102⟩, True.intro⟩, step73103⟩, True.intro⟩, step73104⟩, step73105⟩, step73106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73107 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73108 : Forces 14 118 12 [1,6,9,11,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73109 : Forces 14 118 12 [1,6,9,0,10,4,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120143 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120144 : Forces 14 118 13 [1,6,9,12,10,4,0,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120145 : Forces 14 118 13 [1,6,9,0,10,4,12,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154228 : Forces 14 118 14 [1,6,9,0,10,4,0,8,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154229 : Forces 14 118 14 [1,6,9,13,10,4,0,8,11,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186625 : Forces 14 118 19 [1,6,9,0,10,4,13,8,11,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186626 : Forces 14 118 19 [1,6,9,18,10,4,13,8,11,12,0,3,2] [] Required := by
  refine collision 0 5 6 10 44 ?_
  decide +kernel

theorem step186627 : Forces 14 118 19 [1,6,9,0,10,4,13,8,11,12,18,3,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step186029 : Forces 14 118 18 [1,6,9,0,10,4,13,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step186625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184027 : Forces 14 118 17 [1,6,9,0,10,4,13,8,11,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186029
  decide +kernel

theorem step179008 : Forces 14 118 16 [1,6,9,0,10,4,13,8,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184027
  decide +kernel

theorem step170384 : Forces 14 118 15 [1,6,9,0,10,4,13,8,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179008
  decide +kernel

theorem step154230 : Forces 14 118 14 [1,6,9,0,10,4,13,8,11,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170384
  decide +kernel

theorem step154231 : Forces 14 118 14 [1,6,9,0,10,4,0,8,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120146 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step154228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154229⟩, True.intro⟩, True.intro⟩, step154230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120147 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73110 : Forces 14 118 12 [1,6,9,0,10,4,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step120143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120144⟩, True.intro⟩, True.intro⟩, step120145⟩, True.intro⟩, True.intro⟩, step120146⟩, step120147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120148 : Forces 14 118 13 [1,6,9,0,10,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120149 : Forces 14 118 13 [1,6,9,12,10,4,0,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120150 : Forces 14 118 13 [1,6,9,0,10,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154232 : Forces 14 118 14 [1,6,9,0,10,4,0,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154233 : Forces 14 118 14 [1,6,9,13,10,4,0,8,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186628 : Forces 14 118 19 [1,6,9,0,10,4,13,8,12,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186629 : Forces 14 118 19 [1,6,9,18,10,4,13,8,12,11,0,3,2] [] Required := by
  refine collision 0 5 6 10 44 ?_
  decide +kernel

theorem step186630 : Forces 14 118 19 [1,6,9,0,10,4,13,8,12,11,18,3,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step186030 : Forces 14 118 18 [1,6,9,0,10,4,13,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step186628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184028 : Forces 14 118 17 [1,6,9,0,10,4,13,8,12,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186030
  decide +kernel

theorem step179009 : Forces 14 118 16 [1,6,9,0,10,4,13,8,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184028
  decide +kernel

theorem step170385 : Forces 14 118 15 [1,6,9,0,10,4,13,8,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179009
  decide +kernel

theorem step154234 : Forces 14 118 14 [1,6,9,0,10,4,13,8,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170385
  decide +kernel

theorem step154235 : Forces 14 118 14 [1,6,9,0,10,4,0,8,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120151 : Forces 14 118 13 [1,6,9,0,10,4,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154233⟩, True.intro⟩, True.intro⟩, step154234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120152 : Forces 14 118 13 [1,6,9,0,10,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73111 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step120148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120149⟩, True.intro⟩, True.intro⟩, step120150⟩, True.intro⟩, step120151⟩, True.intro⟩, step120152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73112 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38529 : Forces 14 118 11 [1,6,9,0,10,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73108⟩, True.intro⟩, True.intro⟩, step73109⟩, True.intro⟩, step73110⟩, step73111⟩, step73112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38530 : Forces 14 118 11 [1,6,9,0,0,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step73113 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step120153 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step120154 : Forces 14 118 13 [1,6,9,11,12,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120155 : Forces 14 118 13 [1,6,9,11,0,4,12,8,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step154236 : Forces 14 118 14 [1,6,9,11,0,4,0,8,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154237 : Forces 14 118 14 [1,6,9,11,13,4,0,8,10,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step170386 : Forces 14 118 15 [1,6,9,11,0,4,13,8,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step170387 : Forces 14 118 15 [1,6,9,11,14,4,13,8,10,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step170388 : Forces 14 118 15 [1,6,9,11,0,4,13,8,10,12,14,3,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step154238 : Forces 14 118 14 [1,6,9,11,0,4,13,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step170386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154239 : Forces 14 118 14 [1,6,9,11,0,4,0,8,10,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step120156 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step154236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154237⟩, True.intro⟩, step154238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120157 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73114 : Forces 14 118 12 [1,6,9,11,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step120153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120154⟩, True.intro⟩, step120155⟩, True.intro⟩, True.intro⟩, step120156⟩, step120157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73115 : Forces 14 118 12 [1,6,9,0,11,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73116 : Forces 14 118 12 [1,6,9,0,0,4,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120158 : Forces 14 118 13 [1,6,9,0,0,4,0,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120159 : Forces 14 118 13 [1,6,9,12,0,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120160 : Forces 14 118 13 [1,6,9,0,12,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120161 : Forces 14 118 13 [1,6,9,0,0,4,12,8,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120162 : Forces 14 118 13 [1,6,9,0,0,4,0,8,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73117 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step120158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120159⟩, step120160⟩, True.intro⟩, step120161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73118 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38531 : Forces 14 118 11 [1,6,9,0,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73114⟩, step73115⟩, True.intro⟩, step73116⟩, True.intro⟩, True.intro⟩, step73117⟩, step73118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73119 : Forces 14 118 12 [1,6,9,0,0,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step120163 : Forces 14 118 13 [1,6,9,11,0,4,0,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120164 : Forces 14 118 13 [1,6,9,11,12,4,0,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120165 : Forces 14 118 13 [1,6,9,11,0,4,12,8,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step120166 : Forces 14 118 13 [1,6,9,11,0,4,0,8,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120167 : Forces 14 118 13 [1,6,9,11,0,4,0,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73120 : Forces 14 118 12 [1,6,9,11,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120164⟩, True.intro⟩, step120165⟩, True.intro⟩, step120166⟩, True.intro⟩, step120167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73121 : Forces 14 118 12 [1,6,9,0,11,4,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73122 : Forces 14 118 12 [1,6,9,0,0,4,11,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120168 : Forces 14 118 13 [1,6,9,0,0,4,0,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120169 : Forces 14 118 13 [1,6,9,12,0,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120170 : Forces 14 118 13 [1,6,9,0,12,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120171 : Forces 14 118 13 [1,6,9,0,0,4,12,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120172 : Forces 14 118 13 [1,6,9,0,0,4,0,8,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73123 : Forces 14 118 12 [1,6,9,0,0,4,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step120168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120169⟩, step120170⟩, True.intro⟩, step120171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73124 : Forces 14 118 12 [1,6,9,0,0,4,0,8,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38532 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73120⟩, step73121⟩, True.intro⟩, step73122⟩, True.intro⟩, step73123⟩, True.intro⟩, step73124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38533 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20730 : Forces 14 118 10 [1,6,9,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38528⟩, step38529⟩, True.intro⟩, step38530⟩, True.intro⟩, step38531⟩, step38532⟩, step38533⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
