import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22495 : Forces 14 118 10 [3,1,0,8,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22496 : Forces 14 118 10 [3,1,9,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(132,p 0xdb6daa520e4d11ca40c51852882942),(131,p 0xdb6daa520e4cf1ca40c51852882942),(132,p 0xdb6baa520e4cf1ca40a51852882942),(789,p 0x36daaa9283913c62902946),(658,p 0x1b5554c841c7962948),(263,p 0x5494a4318c),(132,p 0x94a4318c)] ?_
  decide +kernel

theorem step22497 : Forces 14 118 10 [3,1,0,8,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 80 [(4,p 0xdb6daa520e4c831441882c518828c2),(2,p 0xdb6daa520e4c831439882c518828c2),(2,p 0xdb6baa4a0e44731439882c518828c2),(1,p 0xdb6aa64a0e44731439882c418820c2),(1,p 0x36aa6890838631818c6),(3,p 0x2d6b264210)] ?_
  decide +kernel

theorem step42408 : Forces 14 118 11 [3,1,0,8,0,9,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step42409 : Forces 14 118 11 [3,1,10,8,0,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(53,p 0x6db6d5290714831320a40e51872883942),(210,p 0x6db6d525071283111ca40e51872883942),(53,p 0x6db5d525071283111ca40e51872883942),(2421,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step42410 : Forces 14 118 11 [3,1,0,8,10,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36db6a948389418420a2c518828c2),(357,p 0x1b6554c941c420c24418820c2),(358,p 0x1b6554c941c420c24318818c2)] ?_
  decide +kernel

theorem step42411 : Forces 14 118 11 [3,1,0,8,0,9,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6db5ca4a04a4e25262239482c518820c2),(263,p 0x6db5ca4a04a4e252622394824418820c2),(263,p 0x6db54a4a04a4e252622394824418820c2),(790,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step81047 : Forces 14 118 12 [3,1,0,8,0,9,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81048 : Forces 14 118 12 [3,1,11,8,0,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81049 : Forces 14 118 12 [3,1,0,8,11,9,6,0,10,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step129169 : Forces 14 118 13 [3,1,0,8,0,9,6,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129170 : Forces 14 118 13 [3,1,12,8,0,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step129171 : Forces 14 118 13 [3,1,0,8,12,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129172 : Forces 14 118 13 [3,1,0,8,0,9,6,11,10,12,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129173 : Forces 14 118 13 [3,1,0,8,0,9,6,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81050 : Forces 14 118 12 [3,1,0,8,0,9,6,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129170⟩, True.intro⟩, step129171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129172⟩, step129173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81051 : Forces 14 118 12 [3,1,0,8,0,9,6,0,10,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step129174 : Forces 14 118 13 [3,1,0,8,0,9,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129175 : Forces 14 118 13 [3,1,12,8,0,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129176 : Forces 14 118 13 [3,1,0,8,12,9,6,0,10,0,11,5,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step129177 : Forces 14 118 13 [3,1,0,8,0,9,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129178 : Forces 14 118 13 [3,1,0,8,0,9,6,0,10,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81052 : Forces 14 118 12 [3,1,0,8,0,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step129174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129175⟩, True.intro⟩, step129176⟩, True.intro⟩, True.intro⟩, step129177⟩, True.intro⟩, step129178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42412 : Forces 14 118 11 [3,1,0,8,0,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81048⟩, True.intro⟩, step81049⟩, True.intro⟩, True.intro⟩, step81050⟩, True.intro⟩, step81051⟩, step81052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42413 : Forces 14 118 11 [3,1,0,8,0,9,6,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42414 : Forces 14 118 11 [3,1,0,8,0,9,6,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22498 : Forces 14 118 10 [3,1,0,8,0,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42409⟩, True.intro⟩, step42410⟩, True.intro⟩, True.intro⟩, step42411⟩, step42412⟩, step42413⟩, step42414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42415 : Forces 14 118 11 [3,1,0,8,0,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step42416 : Forces 14 118 11 [3,1,10,8,0,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x6db6cb4a0524e4d11ca40a51852882942),(422,p 0x6db64a4a0524e4d11ca40a51852882942),(94,p 0xdb6b92940949c89e3148),(235,p 0xdb2a92940949c89e2948),(141,p 0x1b5d5252822394a),(47,p 0x1b55325281e314a),(93,p 0x6d525291e294a),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step42417 : Forces 14 118 11 [3,1,0,8,10,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42418 : Forces 14 118 11 [3,1,0,8,0,10,6,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6db5ca4a0524e25262239482c518820c2),(526,p 0x6db5ca4a04a4e252622394824418820c2),(527,p 0x6db54a4a04a4e25261e314824418820c2),(263,p 0x36caa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step81053 : Forces 14 118 12 [3,1,0,8,0,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81054 : Forces 14 118 12 [3,1,11,8,0,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step81055 : Forces 14 118 12 [3,1,0,8,11,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step129179 : Forces 14 118 13 [3,1,0,8,0,11,6,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129180 : Forces 14 118 13 [3,1,12,8,0,11,6,9,10,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0xdb66a922d4814a3911ca40a51852882942),(422,p 0xdb66292294814a3911ca40a51852882942),(94,p 0x6db2d491e3148),(235,p 0x6d929491e2948),(141,p 0x1b5ca524394a),(47,p 0x6ca528314a),(93,p 0x6ca528294a),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step129181 : Forces 14 118 13 [3,1,0,8,12,11,6,9,10,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step129182 : Forces 14 118 13 [3,1,0,8,0,11,6,9,10,12,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129183 : Forces 14 118 13 [3,1,0,8,0,11,6,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step81056 : Forces 14 118 12 [3,1,0,8,0,11,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129180⟩, True.intro⟩, step129181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129182⟩, step129183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81057 : Forces 14 118 12 [3,1,0,8,0,0,6,9,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step129184 : Forces 14 118 13 [3,1,0,8,0,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129185 : Forces 14 118 13 [3,1,12,8,0,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158728 : Forces 14 118 14 [3,1,0,8,12,0,6,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158729 : Forces 14 118 14 [3,1,13,8,12,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step158730 : Forces 14 118 14 [3,1,0,8,12,13,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158731 : Forces 14 118 14 [3,1,0,8,12,0,6,9,10,13,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x4c831439882c518828c2),(641,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step129186 : Forces 14 118 13 [3,1,0,8,12,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step158728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158729⟩, True.intro⟩, True.intro⟩, step158730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129187 : Forces 14 118 13 [3,1,0,8,0,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step129188 : Forces 14 118 13 [3,1,0,8,0,0,6,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step81058 : Forces 14 118 12 [3,1,0,8,0,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step129184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129185⟩, True.intro⟩, step129186⟩, step129187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42419 : Forces 14 118 11 [3,1,0,8,0,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81054⟩, True.intro⟩, step81055⟩, step81056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81057⟩, step81058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42420 : Forces 14 118 11 [3,1,0,8,0,0,6,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step42421 : Forces 14 118 11 [3,1,0,8,0,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22499 : Forces 14 118 10 [3,1,0,8,0,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42416⟩, True.intro⟩, step42417⟩, step42418⟩, True.intro⟩, True.intro⟩, step42419⟩, step42420⟩, step42421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42422 : Forces 14 118 11 [3,1,0,8,0,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42423 : Forces 14 118 11 [3,1,10,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step42424 : Forces 14 118 11 [3,1,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81059 : Forces 14 118 12 [3,1,0,8,0,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81060 : Forces 14 118 12 [3,1,11,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step81061 : Forces 14 118 12 [3,1,0,8,11,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(180,p 0x1b6cd524a9483894184a0a34618830c2),(631,p 0x1b6cd524a9483894184a0a2c518828c2),(180,p 0x1b6cd524a928389418420a2c518828c2),(90,p 0xdae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step129189 : Forces 14 118 13 [3,1,0,8,0,10,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129190 : Forces 14 118 13 [3,1,12,8,0,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step129191 : Forces 14 118 13 [3,1,0,8,12,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step129192 : Forces 14 118 13 [3,1,0,8,0,10,6,11,9,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129193 : Forces 14 118 13 [3,1,0,8,0,10,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81062 : Forces 14 118 12 [3,1,0,8,0,10,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129190⟩, True.intro⟩, step129191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129192⟩, step129193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81063 : Forces 14 118 12 [3,1,0,8,0,10,6,0,9,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81064 : Forces 14 118 12 [3,1,0,8,0,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42425 : Forces 14 118 11 [3,1,0,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81060⟩, True.intro⟩, step81061⟩, True.intro⟩, True.intro⟩, step81062⟩, True.intro⟩, step81063⟩, step81064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81065 : Forces 14 118 12 [3,1,0,8,0,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81066 : Forces 14 118 12 [3,1,11,8,0,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step81067 : Forces 14 118 12 [3,1,0,8,11,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step129194 : Forces 14 118 13 [3,1,0,8,0,11,6,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129195 : Forces 14 118 13 [3,1,12,8,0,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129196 : Forces 14 118 13 [3,1,0,8,12,11,6,10,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step129197 : Forces 14 118 13 [3,1,0,8,0,11,6,10,9,12,0,5,2] [] Required := by
  refine priced 9999 [(694,p 0x6cd5a86ad22d682239482c518828c2),(139,p 0x366ad42d692239482c518828c2),(417,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step129198 : Forces 14 118 13 [3,1,0,8,0,11,6,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step81068 : Forces 14 118 12 [3,1,0,8,0,11,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129195⟩, True.intro⟩, step129196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129197⟩, step129198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81069 : Forces 14 118 12 [3,1,0,8,0,0,6,10,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81070 : Forces 14 118 12 [3,1,0,8,0,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42426 : Forces 14 118 11 [3,1,0,8,0,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81066⟩, True.intro⟩, step81067⟩, step81068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81069⟩, step81070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42427 : Forces 14 118 11 [3,1,0,8,0,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step81071 : Forces 14 118 12 [3,1,0,8,0,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81072 : Forces 14 118 12 [3,1,11,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81073 : Forces 14 118 12 [3,1,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step81074 : Forces 14 118 12 [3,1,0,8,0,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step81075 : Forces 14 118 12 [3,1,0,8,0,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81076 : Forces 14 118 12 [3,1,0,8,0,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step42428 : Forces 14 118 11 [3,1,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step81071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81072⟩, True.intro⟩, step81073⟩, step81074⟩, True.intro⟩, step81075⟩, True.intro⟩, step81076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22500 : Forces 14 118 10 [3,1,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42423⟩, True.intro⟩, step42424⟩, step42425⟩, True.intro⟩, step42426⟩, True.intro⟩, step42427⟩, step42428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22501 : Forces 14 118 10 [3,1,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step42429 : Forces 14 118 11 [3,1,0,8,0,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42430 : Forces 14 118 11 [3,1,10,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42431 : Forces 14 118 11 [3,1,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x36daa4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42432 : Forces 14 118 11 [3,1,0,8,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step42433 : Forces 14 118 11 [3,1,0,8,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step81077 : Forces 14 118 12 [3,1,0,8,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81078 : Forces 14 118 12 [3,1,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x1b35492e520e4d11ca40c51852882942),(62,p 0x1b2d492a4a0e4511ca40a51852882942),(27,p 0x1b2d492a4a0e44f18a40a51852882942),(418,p 0x365a9254941c89e3148),(27,p 0x365a924c941c79e3148),(10,p 0x62944c841c79a3148),(99,p 0x5a944c841c79a2948),(275,p 0x14a51321071e314a),(89,p 0x14a51321071a314a),(10,p 0x14a51121071a294a),(179,p 0x21081a294a)] ?_
  decide +kernel

theorem step81079 : Forces 14 118 12 [3,1,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step129199 : Forces 14 118 13 [3,1,0,8,0,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129200 : Forces 14 118 13 [3,1,12,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129201 : Forces 14 118 13 [3,1,0,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step158732 : Forces 14 118 14 [3,1,0,8,0,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158733 : Forces 14 118 14 [3,1,13,8,0,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180323 : Forces 14 118 16 [3,1,0,8,13,11,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180324 : Forces 14 118 16 [3,1,15,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180325 : Forces 14 118 16 [3,1,0,8,13,11,6,12,10,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172725 : Forces 14 118 15 [3,1,0,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step180323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158734 : Forces 14 118 14 [3,1,0,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172725
  decide +kernel

theorem step158735 : Forces 14 118 14 [3,1,0,8,0,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129202 : Forces 14 118 13 [3,1,0,8,0,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158733⟩, True.intro⟩, step158734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129203 : Forces 14 118 13 [3,1,0,8,0,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81080 : Forces 14 118 12 [3,1,0,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step129199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129200⟩, True.intro⟩, step129201⟩, True.intro⟩, True.intro⟩, step129202⟩, True.intro⟩, step129203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129204 : Forces 14 118 13 [3,1,0,8,0,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129205 : Forces 14 118 13 [3,1,12,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158736 : Forces 14 118 14 [3,1,0,8,12,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158737 : Forces 14 118 14 [3,1,13,8,12,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180326 : Forces 14 118 16 [3,1,0,8,12,13,6,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180327 : Forces 14 118 16 [3,1,15,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180328 : Forces 14 118 16 [3,1,0,8,12,13,6,11,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step172726 : Forces 14 118 15 [3,1,0,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step180326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158738 : Forces 14 118 14 [3,1,0,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172726
  decide +kernel

theorem step158739 : Forces 14 118 14 [3,1,0,8,12,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step129206 : Forces 14 118 13 [3,1,0,8,12,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158737⟩, True.intro⟩, True.intro⟩, step158738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158740 : Forces 14 118 14 [3,1,0,8,0,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158741 : Forces 14 118 14 [3,1,13,8,0,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158742 : Forces 14 118 14 [3,1,0,8,13,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158743 : Forces 14 118 14 [3,1,0,8,0,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129207 : Forces 14 118 13 [3,1,0,8,0,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158741⟩, True.intro⟩, step158742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129208 : Forces 14 118 13 [3,1,0,8,0,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step81081 : Forces 14 118 12 [3,1,0,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step129204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129205⟩, True.intro⟩, step129206⟩, step129207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81082 : Forces 14 118 12 [3,1,0,8,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step42434 : Forces 14 118 11 [3,1,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step81077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81078⟩, True.intro⟩, step81079⟩, step81080⟩, True.intro⟩, step81081⟩, True.intro⟩, step81082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42435 : Forces 14 118 11 [3,1,0,8,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a239482c518828c2),(357,p 0x154c941c89e294824418820c2),(358,p 0x154c941c89e294824318818c2)] ?_
  decide +kernel

theorem step22502 : Forces 14 118 10 [3,1,0,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42430⟩, True.intro⟩, step42431⟩, step42432⟩, True.intro⟩, step42433⟩, step42434⟩, step42435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12142 : Forces 14 118 9 [3,1,0,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22496⟩, True.intro⟩, step22497⟩, step22498⟩, True.intro⟩, step22499⟩, step22500⟩, step22501⟩, step22502⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
