import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28313 : Forces 14 118 11 [1,3,0,9,0,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step28314 : Forces 14 118 11 [1,3,10,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8daea9473111ca40c51862883142),(790,p 0xd9ab51555120e61a3148),(263,p 0x9a239ce)] ?_
  decide +kernel

theorem step28315 : Forces 14 118 11 [1,3,0,9,10,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db6a94730939441c834618830c2),(313,p 0x6cd5a8daea94730839441c834618830c2),(417,p 0x6cd5a8baa890730739439c824418820c2),(208,p 0x366ad45d544839839ca24418820c2)] ?_
  decide +kernel

theorem step52287 : Forces 14 118 12 [1,3,0,9,0,5,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52288 : Forces 14 118 12 [1,3,11,9,0,5,10,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52289 : Forces 14 118 12 [1,3,0,9,11,5,10,0,0,7,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x366ad46d72907148308414420834618830c2),(833,p 0xd9ab51754941c420c24418820c2)] ?_
  decide +kernel

theorem step91343 : Forces 14 118 13 [1,3,0,9,0,5,10,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91344 : Forces 14 118 13 [1,3,12,9,0,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91345 : Forces 14 118 13 [1,3,0,9,12,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135201 : Forces 14 118 14 [1,3,0,9,0,5,10,11,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135202 : Forces 14 118 14 [1,3,13,9,0,5,10,11,12,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step135203 : Forces 14 118 14 [1,3,0,9,13,5,10,11,12,7,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0xd9ab50d5a46ad03c618830c2),(214,p 0x6cd5a86ad234518828c2),(171,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step135204 : Forces 14 118 14 [1,3,0,9,0,5,10,11,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91346 : Forces 14 118 13 [1,3,0,9,0,5,10,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135202⟩, True.intro⟩, step135203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91347 : Forces 14 118 13 [1,3,0,9,0,5,10,11,0,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step52290 : Forces 14 118 12 [1,3,0,9,0,5,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91344⟩, True.intro⟩, step91345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91346⟩, True.intro⟩, step91347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91348 : Forces 14 118 13 [1,3,0,9,0,5,10,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91349 : Forces 14 118 13 [1,3,12,9,0,5,10,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91350 : Forces 14 118 13 [1,3,0,9,12,5,10,0,11,7,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x1b356a1ab4972907148308414420834618830c2),(555,p 0x6cd5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step135205 : Forces 14 118 14 [1,3,0,9,0,5,10,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135206 : Forces 14 118 14 [1,3,13,9,0,5,10,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step135207 : Forces 14 118 14 [1,3,0,9,13,5,10,12,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135208 : Forces 14 118 14 [1,3,0,9,0,5,10,12,11,7,13,6,2] [] Required := by
  refine priced 9997 [(185,p 0x26414834618830c2),(371,p 0x22394824418820c2),(925,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step91351 : Forces 14 118 13 [1,3,0,9,0,5,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135206⟩, True.intro⟩, step135207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91352 : Forces 14 118 13 [1,3,0,9,0,5,10,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52291 : Forces 14 118 12 [1,3,0,9,0,5,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91349⟩, True.intro⟩, step91350⟩, True.intro⟩, True.intro⟩, step91351⟩, True.intro⟩, True.intro⟩, step91352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52292 : Forces 14 118 12 [1,3,0,9,0,5,10,0,0,7,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0xdaa4a0e250622394824418820c2),(334,p 0xbaa4a0e250622394824418820c2),(333,p 0xbaa4a0e21061e394824418820c2),(667,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step28316 : Forces 14 118 11 [1,3,0,9,0,5,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52288⟩, True.intro⟩, step52289⟩, True.intro⟩, True.intro⟩, step52290⟩, step52291⟩, True.intro⟩, step52292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52293 : Forces 14 118 12 [1,3,0,9,0,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52294 : Forces 14 118 12 [1,3,11,9,0,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step52295 : Forces 14 118 12 [1,3,0,9,11,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cc4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2),(278,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91353 : Forces 14 118 13 [1,3,0,9,0,5,11,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91354 : Forces 14 118 13 [1,3,12,9,0,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91355 : Forces 14 118 13 [1,3,0,9,12,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135209 : Forces 14 118 14 [1,3,0,9,0,5,11,10,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135210 : Forces 14 118 14 [1,3,13,9,0,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step135211 : Forces 14 118 14 [1,3,0,9,13,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step135212 : Forces 14 118 14 [1,3,0,9,0,5,11,10,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91356 : Forces 14 118 13 [1,3,0,9,0,5,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135210⟩, True.intro⟩, step135211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91357 : Forces 14 118 13 [1,3,0,9,0,5,11,10,0,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step52296 : Forces 14 118 12 [1,3,0,9,0,5,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91354⟩, True.intro⟩, step91355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91356⟩, True.intro⟩, step91357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91358 : Forces 14 118 13 [1,3,0,9,0,5,0,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91359 : Forces 14 118 13 [1,3,12,9,0,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step91360 : Forces 14 118 13 [1,3,0,9,12,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step135213 : Forces 14 118 14 [1,3,0,9,0,5,12,10,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135214 : Forces 14 118 14 [1,3,13,9,0,5,12,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step135215 : Forces 14 118 14 [1,3,0,9,13,5,12,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135216 : Forces 14 118 14 [1,3,0,9,0,5,12,10,11,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step91361 : Forces 14 118 13 [1,3,0,9,0,5,12,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135214⟩, True.intro⟩, step135215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91362 : Forces 14 118 13 [1,3,0,9,0,5,0,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52297 : Forces 14 118 12 [1,3,0,9,0,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91359⟩, True.intro⟩, step91360⟩, True.intro⟩, step91361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52298 : Forces 14 118 12 [1,3,0,9,0,5,0,10,0,7,11,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xb94941120e61e314824418820c2),(667,p 0xb94941120e61e31481c318818c2)] ?_
  decide +kernel

theorem step28317 : Forces 14 118 11 [1,3,0,9,0,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52294⟩, True.intro⟩, step52295⟩, True.intro⟩, step52296⟩, True.intro⟩, step52297⟩, True.intro⟩, step52298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52299 : Forces 14 118 12 [1,3,0,9,0,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step52300 : Forces 14 118 12 [1,3,11,9,0,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 10004 [(488,p 0x366ad435692ea9473111ca40c51862883142),(732,p 0x6cd5a85ad255320e61e3148),(243,p 0x2239ce)] ?_
  decide +kernel

theorem step52301 : Forces 14 118 12 [1,3,0,9,11,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step91363 : Forces 14 118 13 [1,3,0,9,0,5,11,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91364 : Forces 14 118 13 [1,3,12,9,0,5,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91365 : Forces 14 118 13 [1,3,0,9,12,5,11,0,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step135217 : Forces 14 118 14 [1,3,0,9,0,5,11,12,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135218 : Forces 14 118 14 [1,3,13,9,0,5,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step135219 : Forces 14 118 14 [1,3,0,9,13,5,11,12,10,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step135220 : Forces 14 118 14 [1,3,0,9,0,5,11,12,10,7,13,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step91366 : Forces 14 118 13 [1,3,0,9,0,5,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step135217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135218⟩, True.intro⟩, step135219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91367 : Forces 14 118 13 [1,3,0,9,0,5,11,0,10,7,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52302 : Forces 14 118 12 [1,3,0,9,0,5,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91364⟩, True.intro⟩, step91365⟩, True.intro⟩, True.intro⟩, step91366⟩, True.intro⟩, True.intro⟩, step91367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91368 : Forces 14 118 13 [1,3,0,9,0,5,0,11,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91369 : Forces 14 118 13 [1,3,12,9,0,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step91370 : Forces 14 118 13 [1,3,0,9,12,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91371 : Forces 14 118 13 [1,3,0,9,0,5,12,11,10,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91372 : Forces 14 118 13 [1,3,0,9,0,5,0,11,10,7,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step52303 : Forces 14 118 12 [1,3,0,9,0,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91369⟩, True.intro⟩, step91370⟩, True.intro⟩, step91371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52304 : Forces 14 118 12 [1,3,0,9,0,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28318 : Forces 14 118 11 [1,3,0,9,0,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step52299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52300⟩, True.intro⟩, step52301⟩, True.intro⟩, step52302⟩, step52303⟩, True.intro⟩, True.intro⟩, step52304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28319 : Forces 14 118 11 [1,3,0,9,0,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14954 : Forces 14 118 10 [1,3,0,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28314⟩, True.intro⟩, step28315⟩, True.intro⟩, step28316⟩, step28317⟩, step28318⟩, True.intro⟩, step28319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28320 : Forces 14 118 11 [1,3,0,0,9,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step28321 : Forces 14 118 11 [1,3,10,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step28322 : Forces 14 118 11 [1,3,0,10,9,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db6a94730939441c834618830c2),(313,p 0x6cd5a8daea94730839441c834618830c2),(417,p 0x6cd5a8baa890730739439c824418820c2),(208,p 0x366ad45d544839839ca24418820c2)] ?_
  decide +kernel

theorem step52305 : Forces 14 118 12 [1,3,0,0,9,5,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step52306 : Forces 14 118 12 [1,3,11,0,9,5,10,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step91373 : Forces 14 118 13 [1,3,0,11,9,5,10,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step91374 : Forces 14 118 13 [1,3,12,11,9,5,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91375 : Forces 14 118 13 [1,3,0,11,9,5,10,12,0,7,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0xd9ab51b2d2814938a4984a4a34618830c2),(527,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step91376 : Forces 14 118 13 [1,3,0,11,9,5,10,0,12,7,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab4972907148309414420834618830c2),(454,p 0xd9ab50d5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step91377 : Forces 14 118 13 [1,3,0,11,9,5,10,0,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step52307 : Forces 14 118 12 [1,3,0,11,9,5,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91375⟩, step91376⟩, True.intro⟩, step91377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91378 : Forces 14 118 13 [1,3,0,0,9,5,10,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91379 : Forces 14 118 13 [1,3,12,0,9,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91380 : Forces 14 118 13 [1,3,0,12,9,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135221 : Forces 14 118 14 [1,3,0,0,9,5,10,11,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step186455 : Forces 14 118 19 [1,3,13,0,9,5,10,11,12,7,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186456 : Forces 14 118 19 [1,3,13,18,9,5,10,11,12,7,0,6,2] [] Required := by
  refine collision 2 5 6 10 40 ?_
  decide +kernel

theorem step186457 : Forces 14 118 19 [1,3,13,0,9,5,10,11,12,7,18,6,2] [] Required := by
  refine collision 5 8 10 13 26 ?_
  decide +kernel

theorem step185045 : Forces 14 118 18 [1,3,13,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step186455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181072 : Forces 14 118 17 [1,3,13,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step185045
  decide +kernel

theorem step174227 : Forces 14 118 16 [1,3,13,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step181072
  decide +kernel

theorem step161938 : Forces 14 118 15 [1,3,13,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step174227
  decide +kernel

theorem step135222 : Forces 14 118 14 [1,3,13,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step161938
  decide +kernel

theorem step135223 : Forces 14 118 14 [1,3,0,13,9,5,10,11,12,7,0,6,2] [] Required := by
  refine priced 9996 [(667,p 0xd9ab50d5a45ad034618830c2),(166,p 0x6cd5a86ad234618830c2)] ?_
  decide +kernel

theorem step135224 : Forces 14 118 14 [1,3,0,0,9,5,10,11,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91381 : Forces 14 118 13 [1,3,0,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135222⟩, step135223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91382 : Forces 14 118 13 [1,3,0,0,9,5,10,11,0,7,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step52308 : Forces 14 118 12 [1,3,0,0,9,5,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91379⟩, step91380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91381⟩, True.intro⟩, step91382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91383 : Forces 14 118 13 [1,3,0,0,9,5,10,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91384 : Forces 14 118 13 [1,3,12,0,9,5,10,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91385 : Forces 14 118 13 [1,3,0,12,9,5,10,0,11,7,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step135225 : Forces 14 118 14 [1,3,0,0,9,5,10,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135226 : Forces 14 118 14 [1,3,13,0,9,5,10,12,11,7,0,6,2] [] Required := by
  refine priced 10004 [(732,p 0x1b356a1ab48b5a078c41862083102),(488,p 0x6cb5a82108),(731,p 0x5ad6)] ?_
  decide +kernel

theorem step135227 : Forces 14 118 14 [1,3,0,13,9,5,10,12,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step135228 : Forces 14 118 14 [1,3,0,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step91386 : Forces 14 118 13 [1,3,0,0,9,5,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135226⟩, step135227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91387 : Forces 14 118 13 [1,3,0,0,9,5,10,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52309 : Forces 14 118 12 [1,3,0,0,9,5,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91384⟩, step91385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91386⟩, True.intro⟩, True.intro⟩, step91387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52310 : Forces 14 118 12 [1,3,0,0,9,5,10,0,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step28323 : Forces 14 118 11 [1,3,0,0,9,5,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52306⟩, step52307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52308⟩, step52309⟩, True.intro⟩, step52310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52311 : Forces 14 118 12 [1,3,0,0,9,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52312 : Forces 14 118 12 [1,3,11,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step52313 : Forces 14 118 12 [1,3,0,11,9,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step91388 : Forces 14 118 13 [1,3,0,0,9,5,11,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91389 : Forces 14 118 13 [1,3,12,0,9,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91390 : Forces 14 118 13 [1,3,0,12,9,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135229 : Forces 14 118 14 [1,3,0,0,9,5,11,10,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135230 : Forces 14 118 14 [1,3,13,0,9,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step135231 : Forces 14 118 14 [1,3,0,13,9,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step135232 : Forces 14 118 14 [1,3,0,0,9,5,11,10,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91391 : Forces 14 118 13 [1,3,0,0,9,5,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135230⟩, step135231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91392 : Forces 14 118 13 [1,3,0,0,9,5,11,10,0,7,12,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step52314 : Forces 14 118 12 [1,3,0,0,9,5,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91389⟩, step91390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91391⟩, True.intro⟩, step91392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52315 : Forces 14 118 12 [1,3,0,0,9,5,0,10,11,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step52316 : Forces 14 118 12 [1,3,0,0,9,5,0,10,0,7,11,6,2] [] Required := by
  refine priced 9999 [(192,p 0xd9a941528e612728f34618830c2),(962,p 0xb94941120e60e728d24418820c2),(192,p 0xa94941120e60e728d24318818c2),(192,p 0xa94941120e60e728d1c318818c2),(193,p 0xa94941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step28324 : Forces 14 118 11 [1,3,0,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52312⟩, step52313⟩, True.intro⟩, True.intro⟩, step52314⟩, True.intro⟩, step52315⟩, True.intro⟩, step52316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52317 : Forces 14 118 12 [1,3,0,0,9,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step52318 : Forces 14 118 12 [1,3,11,0,9,5,0,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step52319 : Forces 14 118 12 [1,3,0,11,9,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step91393 : Forces 14 118 13 [1,3,0,0,9,5,11,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91394 : Forces 14 118 13 [1,3,12,0,9,5,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91395 : Forces 14 118 13 [1,3,0,12,9,5,11,0,10,7,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step91396 : Forces 14 118 13 [1,3,0,0,9,5,11,12,10,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab40f34618830c2),(215,p 0xd96b5091c318818c2),(107,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step91397 : Forces 14 118 13 [1,3,0,0,9,5,11,0,10,7,12,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step52320 : Forces 14 118 12 [1,3,0,0,9,5,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91394⟩, step91395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91396⟩, True.intro⟩, True.intro⟩, step91397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52321 : Forces 14 118 12 [1,3,0,0,9,5,0,11,10,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step52322 : Forces 14 118 12 [1,3,0,0,9,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28325 : Forces 14 118 11 [1,3,0,0,9,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step52317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52318⟩, step52319⟩, True.intro⟩, True.intro⟩, step52320⟩, step52321⟩, True.intro⟩, True.intro⟩, step52322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28326 : Forces 14 118 11 [1,3,0,0,9,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14955 : Forces 14 118 10 [1,3,0,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28321⟩, step28322⟩, True.intro⟩, True.intro⟩, step28323⟩, step28324⟩, step28325⟩, True.intro⟩, step28326⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
