import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22359 : Forces 14 118 10 [3,1,0,6,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22360 : Forces 14 118 10 [3,1,9,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4d11ca40c51852882942),(2,p 0x1b6d554941c89e3148),(2,p 0x6d54d321071e314a)] ?_
  decide +kernel

theorem step22361 : Forces 14 118 10 [3,1,0,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(805,p 0xdb6daa520e4c831439882c518828c2),(115,p 0xdb6baa4a0e44831439882c518828c2),(229,p 0xdb6aa64a0e44831439882c418820c2),(115,p 0x1ab59344841c18c6),(230,p 0x2d6b264210)] ?_
  decide +kernel

theorem step41925 : Forces 14 118 11 [3,1,0,6,0,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step41926 : Forces 14 118 11 [3,1,10,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step41927 : Forces 14 118 11 [3,1,0,6,10,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x6db6d72907128308414420834618830c2),(333,p 0x36db6b948389418420a34518828c2),(167,p 0x36db6a928389418420a34518828c2),(500,p 0x1b6d554941c420c24418820c2),(500,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80174 : Forces 14 118 12 [3,1,0,6,0,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step80175 : Forces 14 118 12 [3,1,11,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step80176 : Forces 14 118 12 [3,1,0,6,11,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128218 : Forces 14 118 13 [3,1,0,6,0,9,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128219 : Forces 14 118 13 [3,1,12,6,0,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step128220 : Forces 14 118 13 [3,1,0,6,12,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step128221 : Forces 14 118 13 [3,1,0,6,0,9,8,10,11,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128222 : Forces 14 118 13 [3,1,0,6,0,9,8,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80177 : Forces 14 118 12 [3,1,0,6,0,9,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step128218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128219⟩, True.intro⟩, step128220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128221⟩, step128222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80178 : Forces 14 118 12 [3,1,0,6,0,9,8,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80179 : Forces 14 118 12 [3,1,0,6,0,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step41928 : Forces 14 118 11 [3,1,0,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80175⟩, True.intro⟩, step80176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80177⟩, step80178⟩, step80179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80180 : Forces 14 118 12 [3,1,0,6,0,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80181 : Forces 14 118 12 [3,1,11,6,0,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step80182 : Forces 14 118 12 [3,1,0,6,11,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128223 : Forces 14 118 13 [3,1,0,6,0,9,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128224 : Forces 14 118 13 [3,1,12,6,0,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step128225 : Forces 14 118 13 [3,1,0,6,12,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step128226 : Forces 14 118 13 [3,1,0,6,0,9,8,11,10,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128227 : Forces 14 118 13 [3,1,0,6,0,9,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80183 : Forces 14 118 12 [3,1,0,6,0,9,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128224⟩, True.intro⟩, step128225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128226⟩, step128227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80184 : Forces 14 118 12 [3,1,0,6,0,9,8,0,10,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step128228 : Forces 14 118 13 [3,1,0,6,0,9,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128229 : Forces 14 118 13 [3,1,12,6,0,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128230 : Forces 14 118 13 [3,1,0,6,12,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158374 : Forces 14 118 14 [3,1,0,6,0,9,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158375 : Forces 14 118 14 [3,1,13,6,0,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step158376 : Forces 14 118 14 [3,1,0,6,13,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step158377 : Forces 14 118 14 [3,1,0,6,0,9,8,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step128231 : Forces 14 118 13 [3,1,0,6,0,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step158374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158375⟩, True.intro⟩, step158376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128232 : Forces 14 118 13 [3,1,0,6,0,9,8,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step80185 : Forces 14 118 12 [3,1,0,6,0,9,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step128228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128229⟩, True.intro⟩, step128230⟩, True.intro⟩, True.intro⟩, step128231⟩, True.intro⟩, step128232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41929 : Forces 14 118 11 [3,1,0,6,0,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80181⟩, True.intro⟩, step80182⟩, True.intro⟩, True.intro⟩, step80183⟩, True.intro⟩, step80184⟩, step80185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41930 : Forces 14 118 11 [3,1,0,6,0,9,8,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step41931 : Forces 14 118 11 [3,1,0,6,0,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22362 : Forces 14 118 10 [3,1,0,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step41925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41926⟩, True.intro⟩, step41927⟩, True.intro⟩, True.intro⟩, step41928⟩, step41929⟩, step41930⟩, step41931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41932 : Forces 14 118 11 [3,1,0,6,0,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step41933 : Forces 14 118 11 [3,1,10,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step41934 : Forces 14 118 11 [3,1,0,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 102 [(5,p 0x6db6cb4a0524e4c831441882c518828c2),(5,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0x6db54a4a04a4e44731431882c518828c2),(1,p 0x6d54c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step80186 : Forces 14 118 12 [3,1,0,6,0,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step80187 : Forces 14 118 12 [3,1,11,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step80188 : Forces 14 118 12 [3,1,0,6,11,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step128233 : Forces 14 118 13 [3,1,0,6,0,10,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128234 : Forces 14 118 13 [3,1,12,6,0,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step128235 : Forces 14 118 13 [3,1,0,6,12,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step128236 : Forces 14 118 13 [3,1,0,6,0,10,8,9,11,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128237 : Forces 14 118 13 [3,1,0,6,0,10,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step80189 : Forces 14 118 12 [3,1,0,6,0,10,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step128233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128234⟩, True.intro⟩, step128235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128236⟩, step128237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80190 : Forces 14 118 12 [3,1,0,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80191 : Forces 14 118 12 [3,1,0,6,0,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step41935 : Forces 14 118 11 [3,1,0,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80187⟩, True.intro⟩, step80188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80189⟩, step80190⟩, step80191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80192 : Forces 14 118 12 [3,1,0,6,0,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80193 : Forces 14 118 12 [3,1,11,6,0,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step80194 : Forces 14 118 12 [3,1,0,6,11,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80195 : Forces 14 118 12 [3,1,0,6,0,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80196 : Forces 14 118 12 [3,1,0,6,0,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step128238 : Forces 14 118 13 [3,1,0,6,0,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128239 : Forces 14 118 13 [3,1,12,6,0,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128240 : Forces 14 118 13 [3,1,0,6,12,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158378 : Forces 14 118 14 [3,1,0,6,0,12,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158379 : Forces 14 118 14 [3,1,13,6,0,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step158380 : Forces 14 118 14 [3,1,0,6,13,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158381 : Forces 14 118 14 [3,1,0,6,0,12,8,9,10,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step128241 : Forces 14 118 13 [3,1,0,6,0,12,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step158378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158379⟩, True.intro⟩, step158380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128242 : Forces 14 118 13 [3,1,0,6,0,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step80197 : Forces 14 118 12 [3,1,0,6,0,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step128238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128239⟩, True.intro⟩, step128240⟩, step128241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41936 : Forces 14 118 11 [3,1,0,6,0,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80193⟩, True.intro⟩, step80194⟩, step80195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80196⟩, step80197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41937 : Forces 14 118 11 [3,1,0,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step41938 : Forces 14 118 11 [3,1,0,6,0,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22363 : Forces 14 118 10 [3,1,0,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step41932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41933⟩, True.intro⟩, step41934⟩, step41935⟩, True.intro⟩, True.intro⟩, step41936⟩, step41937⟩, step41938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41939 : Forces 14 118 11 [3,1,0,6,0,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41940 : Forces 14 118 11 [3,1,10,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step41941 : Forces 14 118 11 [3,1,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80198 : Forces 14 118 12 [3,1,0,6,0,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80199 : Forces 14 118 12 [3,1,11,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step80200 : Forces 14 118 12 [3,1,0,6,11,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128243 : Forces 14 118 13 [3,1,0,6,0,10,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128244 : Forces 14 118 13 [3,1,12,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step128245 : Forces 14 118 13 [3,1,0,6,12,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step128246 : Forces 14 118 13 [3,1,0,6,0,10,8,11,9,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128247 : Forces 14 118 13 [3,1,0,6,0,10,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80201 : Forces 14 118 12 [3,1,0,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step128243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128244⟩, True.intro⟩, step128245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128246⟩, step128247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80202 : Forces 14 118 12 [3,1,0,6,0,10,8,0,9,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80203 : Forces 14 118 12 [3,1,0,6,0,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step41942 : Forces 14 118 11 [3,1,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80199⟩, True.intro⟩, step80200⟩, True.intro⟩, True.intro⟩, step80201⟩, True.intro⟩, step80202⟩, step80203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80204 : Forces 14 118 12 [3,1,0,6,0,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80205 : Forces 14 118 12 [3,1,11,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step80206 : Forces 14 118 12 [3,1,0,6,11,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36d9aa48a520528e4c831439882c518828c2),(370,p 0x1b6cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step80207 : Forces 14 118 12 [3,1,0,6,0,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80208 : Forces 14 118 12 [3,1,0,6,0,0,8,10,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step80209 : Forces 14 118 12 [3,1,0,6,0,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step41943 : Forces 14 118 11 [3,1,0,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80205⟩, True.intro⟩, step80206⟩, step80207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80208⟩, step80209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41944 : Forces 14 118 11 [3,1,0,6,0,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25ca41c9a2394834518828c2),(1,p 0x366ad454941c89e314824418820c2)] ?_
  decide +kernel

theorem step80210 : Forces 14 118 12 [3,1,0,6,0,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step80211 : Forces 14 118 12 [3,1,11,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step80212 : Forces 14 118 12 [3,1,0,6,11,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step128248 : Forces 14 118 13 [3,1,0,6,0,11,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128249 : Forces 14 118 13 [3,1,12,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step128250 : Forces 14 118 13 [3,1,0,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step158382 : Forces 14 118 14 [3,1,0,6,0,11,8,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158383 : Forces 14 118 14 [3,1,13,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158384 : Forces 14 118 14 [3,1,0,6,13,11,8,12,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step158385 : Forces 14 118 14 [3,1,0,6,0,11,8,12,9,13,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step128251 : Forces 14 118 13 [3,1,0,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step158382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158383⟩, True.intro⟩, step158384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128252 : Forces 14 118 13 [3,1,0,6,0,11,8,0,9,12,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step80213 : Forces 14 118 12 [3,1,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128249⟩, True.intro⟩, step128250⟩, True.intro⟩, True.intro⟩, step128251⟩, True.intro⟩, step128252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128253 : Forces 14 118 13 [3,1,0,6,0,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128254 : Forces 14 118 13 [3,1,12,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step128255 : Forces 14 118 13 [3,1,0,6,12,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0xd9aa48a520528e4c831439882c518828c2),(555,p 0x6cc52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128256 : Forces 14 118 13 [3,1,0,6,0,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step128257 : Forces 14 118 13 [3,1,0,6,0,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step80214 : Forces 14 118 12 [3,1,0,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128254⟩, True.intro⟩, step128255⟩, step128256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80215 : Forces 14 118 12 [3,1,0,6,0,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step41945 : Forces 14 118 11 [3,1,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step80210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80211⟩, True.intro⟩, step80212⟩, step80213⟩, True.intro⟩, step80214⟩, True.intro⟩, step80215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22364 : Forces 14 118 10 [3,1,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step41939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41940⟩, True.intro⟩, step41941⟩, step41942⟩, True.intro⟩, step41943⟩, True.intro⟩, step41944⟩, step41945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22365 : Forces 14 118 10 [3,1,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step41946 : Forces 14 118 11 [3,1,0,6,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41947 : Forces 14 118 11 [3,1,10,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step41948 : Forces 14 118 11 [3,1,0,6,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step41949 : Forces 14 118 11 [3,1,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step80216 : Forces 14 118 12 [3,1,0,6,0,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step80217 : Forces 14 118 12 [3,1,11,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step80218 : Forces 14 118 12 [3,1,0,6,11,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b6ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80219 : Forces 14 118 12 [3,1,0,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6cb4a0524e25262239482c518828c2),(953,p 0xdaa4a5025271e314824418820c2),(476,p 0x94a4294a)] ?_
  decide +kernel

theorem step128258 : Forces 14 118 13 [3,1,0,6,0,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128259 : Forces 14 118 13 [3,1,12,6,0,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128260 : Forces 14 118 13 [3,1,0,6,12,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step158386 : Forces 14 118 14 [3,1,0,6,0,12,8,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158387 : Forces 14 118 14 [3,1,13,6,0,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180245 : Forces 14 118 16 [3,1,0,6,13,12,8,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180246 : Forces 14 118 16 [3,1,15,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180247 : Forces 14 118 16 [3,1,0,6,13,12,8,10,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172540 : Forces 14 118 15 [3,1,0,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step180245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158388 : Forces 14 118 14 [3,1,0,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172540
  decide +kernel

theorem step158389 : Forces 14 118 14 [3,1,0,6,0,12,8,10,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step128261 : Forces 14 118 13 [3,1,0,6,0,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158387⟩, True.intro⟩, step158388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128262 : Forces 14 118 13 [3,1,0,6,0,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80220 : Forces 14 118 12 [3,1,0,6,0,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128259⟩, True.intro⟩, step128260⟩, step128261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80221 : Forces 14 118 12 [3,1,0,6,0,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step41950 : Forces 14 118 11 [3,1,0,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80217⟩, True.intro⟩, step80218⟩, step80219⟩, True.intro⟩, True.intro⟩, step80220⟩, step80221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80222 : Forces 14 118 12 [3,1,0,6,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step80223 : Forces 14 118 12 [3,1,11,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x1b35492e520e4d11ca40c51852882942),(62,p 0x1b2d492a4a0e4511ca40a51852882942),(27,p 0x1b2d492a4a0e44f18a40a51852882942),(418,p 0x365a9254941c89e3148),(27,p 0x365a924c941c79e3148),(10,p 0x62944c841c79a3148),(99,p 0x5a944c841c79a2948),(275,p 0x14a51321071e314a),(89,p 0x14a51321071a314a),(10,p 0x14a51121071a294a),(179,p 0x21081a294a)] ?_
  decide +kernel

theorem step80224 : Forces 14 118 12 [3,1,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80225 : Forces 14 118 12 [3,1,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a4a0e25062239482c518828c2),(666,p 0x1b2d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step128263 : Forces 14 118 13 [3,1,0,6,0,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128264 : Forces 14 118 13 [3,1,12,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128265 : Forces 14 118 13 [3,1,0,6,12,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step158390 : Forces 14 118 14 [3,1,0,6,0,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158391 : Forces 14 118 14 [3,1,13,6,0,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158392 : Forces 14 118 14 [3,1,0,6,13,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158393 : Forces 14 118 14 [3,1,0,6,0,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step128266 : Forces 14 118 13 [3,1,0,6,0,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158391⟩, True.intro⟩, step158392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128267 : Forces 14 118 13 [3,1,0,6,0,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80226 : Forces 14 118 12 [3,1,0,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128264⟩, True.intro⟩, step128265⟩, step128266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80227 : Forces 14 118 12 [3,1,0,6,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step41951 : Forces 14 118 11 [3,1,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80223⟩, True.intro⟩, step80224⟩, step80225⟩, True.intro⟩, step80226⟩, True.intro⟩, step80227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41952 : Forces 14 118 11 [3,1,0,6,0,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b5ca41c9a2394834518828c2),(1,p 0x1554941c89e314824418820c2)] ?_
  decide +kernel

theorem step22366 : Forces 14 118 10 [3,1,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step41946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41947⟩, True.intro⟩, step41948⟩, step41949⟩, True.intro⟩, step41950⟩, step41951⟩, step41952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12117 : Forces 14 118 9 [3,1,0,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22360⟩, True.intro⟩, step22361⟩, step22362⟩, True.intro⟩, step22363⟩, step22364⟩, step22365⟩, step22366⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
