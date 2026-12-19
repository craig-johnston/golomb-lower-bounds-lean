import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33177 : Forces 14 118 11 [1,3,0,9,0,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33178 : Forces 14 118 11 [1,3,10,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step63432 : Forces 14 118 12 [1,3,0,9,10,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step63433 : Forces 14 118 12 [1,3,11,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step63434 : Forces 14 118 12 [1,3,0,9,10,11,8,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step63435 : Forces 14 118 12 [1,3,0,9,10,0,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63436 : Forces 14 118 12 [1,3,0,9,10,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step63437 : Forces 14 118 12 [1,3,0,9,10,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33179 : Forces 14 118 11 [1,3,0,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63433⟩, True.intro⟩, True.intro⟩, step63434⟩, True.intro⟩, step63435⟩, step63436⟩, True.intro⟩, step63437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63438 : Forces 14 118 12 [1,3,0,9,0,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110230 : Forces 14 118 13 [1,3,11,9,0,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step110231 : Forces 14 118 13 [1,3,11,9,12,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step110232 : Forces 14 118 13 [1,3,11,9,0,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step110233 : Forces 14 118 13 [1,3,11,9,0,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110234 : Forces 14 118 13 [1,3,11,9,0,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step63439 : Forces 14 118 12 [1,3,11,9,0,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110231⟩, True.intro⟩, True.intro⟩, step110232⟩, step110233⟩, True.intro⟩, step110234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110235 : Forces 14 118 13 [1,3,0,9,11,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110236 : Forces 14 118 13 [1,3,12,9,11,10,8,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step110237 : Forces 14 118 13 [1,3,0,9,11,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step110238 : Forces 14 118 13 [1,3,0,9,11,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110239 : Forces 14 118 13 [1,3,0,9,11,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63440 : Forces 14 118 12 [1,3,0,9,11,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110237⟩, step110238⟩, True.intro⟩, step110239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110240 : Forces 14 118 13 [1,3,0,9,0,10,8,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149044 : Forces 14 118 14 [1,3,12,9,0,10,8,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149045 : Forces 14 118 14 [1,3,12,9,13,10,8,11,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149046 : Forces 14 118 14 [1,3,12,9,0,10,8,11,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149047 : Forces 14 118 14 [1,3,12,9,0,10,8,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110241 : Forces 14 118 13 [1,3,12,9,0,10,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149046⟩, True.intro⟩, step149047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149048 : Forces 14 118 14 [1,3,0,9,12,10,8,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149049 : Forces 14 118 14 [1,3,13,9,12,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step149050 : Forces 14 118 14 [1,3,0,9,12,10,8,11,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149051 : Forces 14 118 14 [1,3,0,9,12,10,8,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110242 : Forces 14 118 13 [1,3,0,9,12,10,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149050⟩, True.intro⟩, step149051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110243 : Forces 14 118 13 [1,3,0,9,0,10,8,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110244 : Forces 14 118 13 [1,3,0,9,0,10,8,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63441 : Forces 14 118 12 [1,3,0,9,0,10,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110241⟩, True.intro⟩, step110242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110243⟩, True.intro⟩, step110244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110245 : Forces 14 118 13 [1,3,0,9,0,10,8,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step149052 : Forces 14 118 14 [1,3,12,9,0,10,8,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step149053 : Forces 14 118 14 [1,3,12,9,13,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149054 : Forces 14 118 14 [1,3,12,9,0,10,8,13,11,6,0,5,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step149055 : Forces 14 118 14 [1,3,12,9,0,10,8,0,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110246 : Forces 14 118 13 [1,3,12,9,0,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149053⟩, True.intro⟩, True.intro⟩, step149054⟩, True.intro⟩, True.intro⟩, step149055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110247 : Forces 14 118 13 [1,3,0,9,12,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step149056 : Forces 14 118 14 [1,3,0,9,0,10,8,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149057 : Forces 14 118 14 [1,3,13,9,0,10,8,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149058 : Forces 14 118 14 [1,3,0,9,13,10,8,12,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step149059 : Forces 14 118 14 [1,3,0,9,0,10,8,12,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110248 : Forces 14 118 13 [1,3,0,9,0,10,8,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149057⟩, True.intro⟩, step149058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110249 : Forces 14 118 13 [1,3,0,9,0,10,8,0,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63442 : Forces 14 118 12 [1,3,0,9,0,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110246⟩, True.intro⟩, step110247⟩, True.intro⟩, True.intro⟩, step110248⟩, True.intro⟩, True.intro⟩, step110249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63443 : Forces 14 118 12 [1,3,0,9,0,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33180 : Forces 14 118 11 [1,3,0,9,0,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63439⟩, True.intro⟩, step63440⟩, True.intro⟩, True.intro⟩, step63441⟩, step63442⟩, True.intro⟩, step63443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63444 : Forces 14 118 12 [1,3,0,9,0,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63445 : Forces 14 118 12 [1,3,11,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 10001 [(833,p 0x366ad45ca4a0524e44f18a40a51852882942),(417,p 0x6cd5a8a94940949c89e3148),(417,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110250 : Forces 14 118 13 [1,3,0,9,11,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110251 : Forces 14 118 13 [1,3,12,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step110252 : Forces 14 118 13 [1,3,0,9,11,12,8,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step110253 : Forces 14 118 13 [1,3,0,9,11,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110254 : Forces 14 118 13 [1,3,0,9,11,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63446 : Forces 14 118 12 [1,3,0,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110251⟩, True.intro⟩, True.intro⟩, step110252⟩, True.intro⟩, True.intro⟩, step110253⟩, True.intro⟩, step110254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110255 : Forces 14 118 13 [1,3,0,9,0,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149060 : Forces 14 118 14 [1,3,12,9,0,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149061 : Forces 14 118 14 [1,3,12,9,13,11,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step149062 : Forces 14 118 14 [1,3,12,9,0,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149063 : Forces 14 118 14 [1,3,12,9,0,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110256 : Forces 14 118 13 [1,3,12,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149062⟩, True.intro⟩, step149063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149064 : Forces 14 118 14 [1,3,0,9,12,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149065 : Forces 14 118 14 [1,3,13,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149066 : Forces 14 118 14 [1,3,0,9,12,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149067 : Forces 14 118 14 [1,3,0,9,12,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110257 : Forces 14 118 13 [1,3,0,9,12,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149066⟩, True.intro⟩, step149067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110258 : Forces 14 118 13 [1,3,0,9,0,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110259 : Forces 14 118 13 [1,3,0,9,0,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63447 : Forces 14 118 12 [1,3,0,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110256⟩, True.intro⟩, step110257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110258⟩, True.intro⟩, step110259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110260 : Forces 14 118 13 [1,3,0,9,0,0,8,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step110261 : Forces 14 118 13 [1,3,12,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step110262 : Forces 14 118 13 [1,3,0,9,12,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step149068 : Forces 14 118 14 [1,3,0,9,0,12,8,10,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149069 : Forces 14 118 14 [1,3,13,9,0,12,8,10,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149070 : Forces 14 118 14 [1,3,0,9,13,12,8,10,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149071 : Forces 14 118 14 [1,3,0,9,0,12,8,10,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110263 : Forces 14 118 13 [1,3,0,9,0,12,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149069⟩, True.intro⟩, step149070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110264 : Forces 14 118 13 [1,3,0,9,0,0,8,10,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63448 : Forces 14 118 12 [1,3,0,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110261⟩, True.intro⟩, step110262⟩, step110263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63449 : Forces 14 118 12 [1,3,0,9,0,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33181 : Forces 14 118 11 [1,3,0,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63445⟩, True.intro⟩, step63446⟩, step63447⟩, True.intro⟩, True.intro⟩, step63448⟩, True.intro⟩, step63449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63450 : Forces 14 118 12 [1,3,0,9,0,0,8,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step63451 : Forces 14 118 12 [1,3,11,9,0,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4cf1ca40a51852882942),(167,p 0x366ad42d692a520e4cf1ca40a51852882942),(333,p 0x365ad454941c89a2948)] ?_
  decide +kernel

theorem step63452 : Forces 14 118 12 [1,3,0,9,11,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110265 : Forces 14 118 13 [1,3,0,9,0,11,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110266 : Forces 14 118 13 [1,3,12,9,0,11,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110267 : Forces 14 118 13 [1,3,0,9,12,11,8,0,10,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step149072 : Forces 14 118 14 [1,3,0,9,0,11,8,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149073 : Forces 14 118 14 [1,3,13,9,0,11,8,12,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149074 : Forces 14 118 14 [1,3,0,9,13,11,8,12,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step149075 : Forces 14 118 14 [1,3,0,9,0,11,8,12,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110268 : Forces 14 118 13 [1,3,0,9,0,11,8,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149073⟩, True.intro⟩, step149074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110269 : Forces 14 118 13 [1,3,0,9,0,11,8,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63453 : Forces 14 118 12 [1,3,0,9,0,11,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110266⟩, True.intro⟩, step110267⟩, True.intro⟩, True.intro⟩, step110268⟩, True.intro⟩, True.intro⟩, step110269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110270 : Forces 14 118 13 [1,3,0,9,0,0,8,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step110271 : Forces 14 118 13 [1,3,12,9,0,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110272 : Forces 14 118 13 [1,3,0,9,12,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step149076 : Forces 14 118 14 [1,3,0,9,0,12,8,11,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149077 : Forces 14 118 14 [1,3,13,9,0,12,8,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149078 : Forces 14 118 14 [1,3,0,9,13,12,8,11,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149079 : Forces 14 118 14 [1,3,0,9,0,12,8,11,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110273 : Forces 14 118 13 [1,3,0,9,0,12,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149077⟩, True.intro⟩, step149078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110274 : Forces 14 118 13 [1,3,0,9,0,0,8,11,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63454 : Forces 14 118 12 [1,3,0,9,0,0,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110271⟩, True.intro⟩, step110272⟩, step110273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63455 : Forces 14 118 12 [1,3,0,9,0,0,8,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33182 : Forces 14 118 11 [1,3,0,9,0,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63451⟩, True.intro⟩, step63452⟩, step63453⟩, True.intro⟩, step63454⟩, True.intro⟩, True.intro⟩, step63455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33183 : Forces 14 118 11 [1,3,0,9,0,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17618 : Forces 14 118 10 [1,3,0,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33178⟩, True.intro⟩, step33179⟩, step33180⟩, True.intro⟩, step33181⟩, step33182⟩, True.intro⟩, step33183⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
