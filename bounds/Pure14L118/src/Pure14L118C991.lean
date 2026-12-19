import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22367 : Forces 14 118 10 [3,1,0,6,0,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step22368 : Forces 14 118 10 [3,1,9,6,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154d11ca40c51852882942),(2,p 0x1b6d529282689e3148),(2,p 0x6d54c94a089e314a)] ?_
  decide +kernel

theorem step22369 : Forces 14 118 10 [3,1,0,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 40 [(2,p 0xdb6d9694154c8314418834618828c2),(1,p 0xdb6d9694154c831439882c518828c2),(1,p 0xdb6b94941344731439882c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step41953 : Forces 14 118 11 [3,1,0,6,0,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step41954 : Forces 14 118 11 [3,1,10,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step41955 : Forces 14 118 11 [3,1,0,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step80228 : Forces 14 118 12 [3,1,0,6,0,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step80229 : Forces 14 118 12 [3,1,11,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step80230 : Forces 14 118 12 [3,1,0,6,11,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(139,p 0xdb6d96940a49c4a4c34618830c2),(694,p 0xdb6d96940a49c4a4c34518828c2),(139,p 0xdb6a94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step80231 : Forces 14 118 12 [3,1,0,6,0,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80232 : Forces 14 118 12 [3,1,0,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80233 : Forces 14 118 12 [3,1,0,6,0,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step41956 : Forces 14 118 11 [3,1,0,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80229⟩, True.intro⟩, step80230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80231⟩, step80232⟩, step80233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80234 : Forces 14 118 12 [3,1,0,6,0,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80235 : Forces 14 118 12 [3,1,11,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step80236 : Forces 14 118 12 [3,1,0,6,11,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128268 : Forces 14 118 13 [3,1,0,6,0,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128269 : Forces 14 118 13 [3,1,12,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step128270 : Forces 14 118 13 [3,1,0,6,12,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step128271 : Forces 14 118 13 [3,1,0,6,0,9,11,8,10,12,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128272 : Forces 14 118 13 [3,1,0,6,0,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80237 : Forces 14 118 12 [3,1,0,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128269⟩, True.intro⟩, step128270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128271⟩, step128272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80238 : Forces 14 118 12 [3,1,0,6,0,9,0,8,10,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step80239 : Forces 14 118 12 [3,1,0,6,0,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step41957 : Forces 14 118 11 [3,1,0,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80235⟩, True.intro⟩, step80236⟩, True.intro⟩, step80237⟩, True.intro⟩, True.intro⟩, step80238⟩, step80239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41958 : Forces 14 118 11 [3,1,0,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80240 : Forces 14 118 12 [3,1,0,6,0,9,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80241 : Forces 14 118 12 [3,1,11,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step80242 : Forces 14 118 12 [3,1,0,6,11,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step128273 : Forces 14 118 13 [3,1,0,6,0,9,11,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128274 : Forces 14 118 13 [3,1,12,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step158394 : Forces 14 118 14 [3,1,0,6,12,9,11,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158395 : Forces 14 118 14 [3,1,13,6,12,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158396 : Forces 14 118 14 [3,1,0,6,12,9,11,8,13,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158397 : Forces 14 118 14 [3,1,0,6,12,9,11,8,0,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step128275 : Forces 14 118 13 [3,1,0,6,12,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step158394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158396⟩, step158397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128276 : Forces 14 118 13 [3,1,0,6,0,9,11,8,12,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step128277 : Forces 14 118 13 [3,1,0,6,0,9,11,8,0,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step80243 : Forces 14 118 12 [3,1,0,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step128273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128274⟩, True.intro⟩, step128275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128276⟩, step128277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128278 : Forces 14 118 13 [3,1,0,6,0,9,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128279 : Forces 14 118 13 [3,1,12,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step128280 : Forces 14 118 13 [3,1,0,6,12,9,0,8,11,0,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158398 : Forces 14 118 14 [3,1,0,6,0,9,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158399 : Forces 14 118 14 [3,1,13,6,0,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158400 : Forces 14 118 14 [3,1,0,6,13,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158401 : Forces 14 118 14 [3,1,0,6,0,9,12,8,11,13,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step128281 : Forces 14 118 13 [3,1,0,6,0,9,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158399⟩, True.intro⟩, step158400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128282 : Forces 14 118 13 [3,1,0,6,0,9,0,8,11,12,10,5,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step80244 : Forces 14 118 12 [3,1,0,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step128278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128279⟩, True.intro⟩, step128280⟩, True.intro⟩, step128281⟩, True.intro⟩, True.intro⟩, step128282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80245 : Forces 14 118 12 [3,1,0,6,0,9,0,8,0,11,10,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step41959 : Forces 14 118 11 [3,1,0,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step80240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80241⟩, True.intro⟩, step80242⟩, True.intro⟩, step80243⟩, True.intro⟩, step80244⟩, step80245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22370 : Forces 14 118 10 [3,1,0,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step41953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41954⟩, True.intro⟩, step41955⟩, True.intro⟩, step41956⟩, True.intro⟩, step41957⟩, step41958⟩, step41959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41960 : Forces 14 118 11 [3,1,0,6,0,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step41961 : Forces 14 118 11 [3,1,10,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step41962 : Forces 14 118 11 [3,1,0,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6db6cb4a0524e4c831441882c518828c2),(370,p 0x6db5ca4a04a4e4c831439882c518828c2),(185,p 0x6db5ca4a04a4e44731431882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step80246 : Forces 14 118 12 [3,1,0,6,0,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step80247 : Forces 14 118 12 [3,1,11,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step80248 : Forces 14 118 12 [3,1,0,6,11,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80249 : Forces 14 118 12 [3,1,0,6,0,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80250 : Forces 14 118 12 [3,1,0,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step128283 : Forces 14 118 13 [3,1,0,6,0,10,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128284 : Forces 14 118 13 [3,1,12,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128285 : Forces 14 118 13 [3,1,0,6,12,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158402 : Forces 14 118 14 [3,1,0,6,0,10,9,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158403 : Forces 14 118 14 [3,1,13,6,0,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step158404 : Forces 14 118 14 [3,1,0,6,13,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158405 : Forces 14 118 14 [3,1,0,6,0,10,9,8,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step128286 : Forces 14 118 13 [3,1,0,6,0,10,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step158402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158403⟩, True.intro⟩, step158404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128287 : Forces 14 118 13 [3,1,0,6,0,10,9,8,0,12,11,5,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80251 : Forces 14 118 12 [3,1,0,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step128283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128284⟩, True.intro⟩, step128285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128286⟩, step128287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41963 : Forces 14 118 11 [3,1,0,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80247⟩, True.intro⟩, step80248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80249⟩, step80250⟩, step80251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80252 : Forces 14 118 12 [3,1,0,6,0,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80253 : Forces 14 118 12 [3,1,11,6,0,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step80254 : Forces 14 118 12 [3,1,0,6,11,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step128288 : Forces 14 118 13 [3,1,0,6,0,11,9,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128289 : Forces 14 118 13 [3,1,12,6,0,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step128290 : Forces 14 118 13 [3,1,0,6,12,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step128291 : Forces 14 118 13 [3,1,0,6,0,11,9,8,10,12,0,5,2] [] Required := by
  refine priced 9999 [(694,p 0x6cd5a86ad22d682239482c518828c2),(139,p 0x366ad42d692239482c518828c2),(417,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step128292 : Forces 14 118 13 [3,1,0,6,0,11,9,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step80255 : Forces 14 118 12 [3,1,0,6,0,11,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128289⟩, True.intro⟩, step128290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128291⟩, step128292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80256 : Forces 14 118 12 [3,1,0,6,0,0,9,8,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step80257 : Forces 14 118 12 [3,1,0,6,0,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step41964 : Forces 14 118 11 [3,1,0,6,0,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80253⟩, True.intro⟩, step80254⟩, step80255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80256⟩, step80257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41965 : Forces 14 118 11 [3,1,0,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step41966 : Forces 14 118 11 [3,1,0,6,0,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22371 : Forces 14 118 10 [3,1,0,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step41960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41961⟩, True.intro⟩, step41962⟩, step41963⟩, True.intro⟩, True.intro⟩, step41964⟩, step41965⟩, step41966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41967 : Forces 14 118 11 [3,1,0,6,0,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step41968 : Forces 14 118 11 [3,1,10,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step41969 : Forces 14 118 11 [3,1,0,6,10,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x6db35491aa4154c9314418834618830c2),(85,p 0x6db354916a4154c831439882c518828c2),(342,p 0x6db2d4914a41344731431882c518828c2),(598,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step80258 : Forces 14 118 12 [3,1,0,6,0,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80259 : Forces 14 118 12 [3,1,11,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step80260 : Forces 14 118 12 [3,1,0,6,11,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step128293 : Forces 14 118 13 [3,1,0,6,0,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128294 : Forces 14 118 13 [3,1,12,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step128295 : Forces 14 118 13 [3,1,0,6,12,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step128296 : Forces 14 118 13 [3,1,0,6,0,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step128297 : Forces 14 118 13 [3,1,0,6,0,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80261 : Forces 14 118 12 [3,1,0,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step128293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128294⟩, True.intro⟩, step128295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128296⟩, step128297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80262 : Forces 14 118 12 [3,1,0,6,0,10,0,8,9,11,0,5,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step128298 : Forces 14 118 13 [3,1,0,6,0,10,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128299 : Forces 14 118 13 [3,1,12,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128300 : Forces 14 118 13 [3,1,0,6,12,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158406 : Forces 14 118 14 [3,1,0,6,0,10,12,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158407 : Forces 14 118 14 [3,1,13,6,0,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step158408 : Forces 14 118 14 [3,1,0,6,13,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158409 : Forces 14 118 14 [3,1,0,6,0,10,12,8,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step128301 : Forces 14 118 13 [3,1,0,6,0,10,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step158406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158407⟩, True.intro⟩, step158408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128302 : Forces 14 118 13 [3,1,0,6,0,10,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80263 : Forces 14 118 12 [3,1,0,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step128298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128299⟩, True.intro⟩, step128300⟩, True.intro⟩, step128301⟩, True.intro⟩, True.intro⟩, step128302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41970 : Forces 14 118 11 [3,1,0,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80259⟩, True.intro⟩, step80260⟩, True.intro⟩, step80261⟩, True.intro⟩, True.intro⟩, step80262⟩, step80263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80264 : Forces 14 118 12 [3,1,0,6,0,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80265 : Forces 14 118 12 [3,1,11,6,0,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step80266 : Forces 14 118 12 [3,1,0,6,11,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step128303 : Forces 14 118 13 [3,1,0,6,0,11,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128304 : Forces 14 118 13 [3,1,12,6,0,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step128305 : Forces 14 118 13 [3,1,0,6,12,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128306 : Forces 14 118 13 [3,1,0,6,0,11,10,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step128307 : Forces 14 118 13 [3,1,0,6,0,11,10,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step80267 : Forces 14 118 12 [3,1,0,6,0,11,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step128303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128304⟩, True.intro⟩, step128305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128306⟩, step128307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80268 : Forces 14 118 12 [3,1,0,6,0,0,10,8,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step80269 : Forces 14 118 12 [3,1,0,6,0,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step41971 : Forces 14 118 11 [3,1,0,6,0,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80265⟩, True.intro⟩, step80266⟩, step80267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80268⟩, step80269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41972 : Forces 14 118 11 [3,1,0,6,0,0,0,8,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step41973 : Forces 14 118 11 [3,1,0,6,0,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22372 : Forces 14 118 10 [3,1,0,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step41967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41968⟩, True.intro⟩, step41969⟩, step41970⟩, step41971⟩, True.intro⟩, True.intro⟩, step41972⟩, step41973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22373 : Forces 14 118 10 [3,1,0,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step41974 : Forces 14 118 11 [3,1,0,6,0,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step41975 : Forces 14 118 11 [3,1,10,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step41976 : Forces 14 118 11 [3,1,0,6,10,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step80270 : Forces 14 118 12 [3,1,0,6,0,10,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80271 : Forces 14 118 12 [3,1,11,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x32a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step128308 : Forces 14 118 13 [3,1,0,6,11,10,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128309 : Forces 14 118 13 [3,1,12,6,11,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158410 : Forces 14 118 14 [3,1,0,6,11,10,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158411 : Forces 14 118 14 [3,1,13,6,11,10,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158412 : Forces 14 118 14 [3,1,0,6,11,10,12,8,13,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158413 : Forces 14 118 14 [3,1,0,6,11,10,12,8,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step128310 : Forces 14 118 13 [3,1,0,6,11,10,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158412⟩, step158413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128311 : Forces 14 118 13 [3,1,0,6,11,10,0,8,12,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step128312 : Forces 14 118 13 [3,1,0,6,11,10,0,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step80272 : Forces 14 118 12 [3,1,0,6,11,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128310⟩, True.intro⟩, step128311⟩, step128312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128313 : Forces 14 118 13 [3,1,0,6,0,10,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128314 : Forces 14 118 13 [3,1,12,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158414 : Forces 14 118 14 [3,1,0,6,12,10,11,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158415 : Forces 14 118 14 [3,1,13,6,12,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158416 : Forces 14 118 14 [3,1,0,6,12,10,11,8,13,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step158417 : Forces 14 118 14 [3,1,0,6,12,10,11,8,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step128315 : Forces 14 118 13 [3,1,0,6,12,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158416⟩, step158417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158418 : Forces 14 118 14 [3,1,0,6,0,10,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158419 : Forces 14 118 14 [3,1,13,6,0,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158420 : Forces 14 118 14 [3,1,0,6,13,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158421 : Forces 14 118 14 [3,1,0,6,0,10,11,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step128316 : Forces 14 118 13 [3,1,0,6,0,10,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158419⟩, True.intro⟩, step158420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128317 : Forces 14 118 13 [3,1,0,6,0,10,11,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step80273 : Forces 14 118 12 [3,1,0,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128314⟩, True.intro⟩, step128315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128316⟩, step128317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128318 : Forces 14 118 13 [3,1,0,6,0,10,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128319 : Forces 14 118 13 [3,1,12,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158422 : Forces 14 118 14 [3,1,0,6,12,10,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158423 : Forces 14 118 14 [3,1,13,6,12,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180248 : Forces 14 118 16 [3,1,0,6,12,10,13,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180249 : Forces 14 118 16 [3,1,15,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180250 : Forces 14 118 16 [3,1,0,6,12,10,13,8,11,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172541 : Forces 14 118 15 [3,1,0,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step180248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158424 : Forces 14 118 14 [3,1,0,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172541
  decide +kernel

theorem step158425 : Forces 14 118 14 [3,1,0,6,12,10,0,8,11,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step128320 : Forces 14 118 13 [3,1,0,6,12,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158424⟩, True.intro⟩, True.intro⟩, step158425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158426 : Forces 14 118 14 [3,1,0,6,0,10,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158427 : Forces 14 118 14 [3,1,13,6,0,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158428 : Forces 14 118 14 [3,1,0,6,13,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158429 : Forces 14 118 14 [3,1,0,6,0,10,12,8,11,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step128321 : Forces 14 118 13 [3,1,0,6,0,10,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158427⟩, True.intro⟩, step158428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128322 : Forces 14 118 13 [3,1,0,6,0,10,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80274 : Forces 14 118 12 [3,1,0,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128319⟩, True.intro⟩, step128320⟩, True.intro⟩, step128321⟩, True.intro⟩, True.intro⟩, step128322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80275 : Forces 14 118 12 [3,1,0,6,0,10,0,8,0,11,9,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step41977 : Forces 14 118 11 [3,1,0,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80271⟩, True.intro⟩, step80272⟩, True.intro⟩, step80273⟩, True.intro⟩, step80274⟩, step80275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80276 : Forces 14 118 12 [3,1,0,6,0,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step80277 : Forces 14 118 12 [3,1,11,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step128323 : Forces 14 118 13 [3,1,0,6,11,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128324 : Forces 14 118 13 [3,1,12,6,11,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158430 : Forces 14 118 14 [3,1,0,6,11,12,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158431 : Forces 14 118 14 [3,1,13,6,11,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180251 : Forces 14 118 16 [3,1,0,6,11,12,10,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180252 : Forces 14 118 16 [3,1,15,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180253 : Forces 14 118 16 [3,1,0,6,11,12,10,8,13,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step172542 : Forces 14 118 15 [3,1,0,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step180251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158432 : Forces 14 118 14 [3,1,0,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172542
  decide +kernel

theorem step158433 : Forces 14 118 14 [3,1,0,6,11,12,10,8,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step128325 : Forces 14 118 13 [3,1,0,6,11,12,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158432⟩, step158433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158434 : Forces 14 118 14 [3,1,0,6,11,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158435 : Forces 14 118 14 [3,1,13,6,11,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158436 : Forces 14 118 14 [3,1,0,6,11,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158437 : Forces 14 118 14 [3,1,0,6,11,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 4998 [(128,p 0x4c831439882c518828c2),(641,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step128326 : Forces 14 118 13 [3,1,0,6,11,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158435⟩, True.intro⟩, True.intro⟩, step158436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128327 : Forces 14 118 13 [3,1,0,6,11,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step80278 : Forces 14 118 12 [3,1,0,6,11,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128324⟩, True.intro⟩, True.intro⟩, step128325⟩, True.intro⟩, True.intro⟩, step128326⟩, step128327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128328 : Forces 14 118 13 [3,1,0,6,0,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128329 : Forces 14 118 13 [3,1,12,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128330 : Forces 14 118 13 [3,1,0,6,12,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step158438 : Forces 14 118 14 [3,1,0,6,0,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158439 : Forces 14 118 14 [3,1,13,6,0,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158440 : Forces 14 118 14 [3,1,0,6,13,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158441 : Forces 14 118 14 [3,1,0,6,0,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step128331 : Forces 14 118 13 [3,1,0,6,0,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158439⟩, True.intro⟩, step158440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128332 : Forces 14 118 13 [3,1,0,6,0,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step80279 : Forces 14 118 12 [3,1,0,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128329⟩, True.intro⟩, step128330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128331⟩, step128332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128333 : Forces 14 118 13 [3,1,0,6,0,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128334 : Forces 14 118 13 [3,1,12,6,0,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128335 : Forces 14 118 13 [3,1,0,6,12,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step158442 : Forces 14 118 14 [3,1,0,6,0,12,10,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158443 : Forces 14 118 14 [3,1,13,6,0,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158444 : Forces 14 118 14 [3,1,0,6,13,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158445 : Forces 14 118 14 [3,1,0,6,0,12,10,8,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step128336 : Forces 14 118 13 [3,1,0,6,0,12,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158443⟩, True.intro⟩, step158444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128337 : Forces 14 118 13 [3,1,0,6,0,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step80280 : Forces 14 118 12 [3,1,0,6,0,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128334⟩, True.intro⟩, step128335⟩, step128336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80281 : Forces 14 118 12 [3,1,0,6,0,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step41978 : Forces 14 118 11 [3,1,0,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80277⟩, True.intro⟩, step80278⟩, step80279⟩, True.intro⟩, True.intro⟩, step80280⟩, step80281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80282 : Forces 14 118 12 [3,1,0,6,0,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step80283 : Forces 14 118 12 [3,1,11,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step128338 : Forces 14 118 13 [3,1,0,6,11,0,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step128339 : Forces 14 118 13 [3,1,12,6,11,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158446 : Forces 14 118 14 [3,1,0,6,11,12,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158447 : Forces 14 118 14 [3,1,13,6,11,12,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180254 : Forces 14 118 16 [3,1,0,6,11,12,13,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180255 : Forces 14 118 16 [3,1,15,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180256 : Forces 14 118 16 [3,1,0,6,11,12,13,8,10,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step172543 : Forces 14 118 15 [3,1,0,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step180254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158448 : Forces 14 118 14 [3,1,0,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172543
  decide +kernel

theorem step158449 : Forces 14 118 14 [3,1,0,6,11,12,0,8,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step128340 : Forces 14 118 13 [3,1,0,6,11,12,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158448⟩, True.intro⟩, True.intro⟩, step158449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158450 : Forces 14 118 14 [3,1,0,6,11,0,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158451 : Forces 14 118 14 [3,1,13,6,11,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158452 : Forces 14 118 14 [3,1,0,6,11,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158453 : Forces 14 118 14 [3,1,0,6,11,0,12,8,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step128341 : Forces 14 118 13 [3,1,0,6,11,0,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158451⟩, True.intro⟩, True.intro⟩, step158452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128342 : Forces 14 118 13 [3,1,0,6,11,0,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step80284 : Forces 14 118 12 [3,1,0,6,11,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128339⟩, True.intro⟩, True.intro⟩, step128340⟩, step128341⟩, True.intro⟩, True.intro⟩, step128342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128343 : Forces 14 118 13 [3,1,0,6,0,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128344 : Forces 14 118 13 [3,1,12,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128345 : Forces 14 118 13 [3,1,0,6,12,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158454 : Forces 14 118 14 [3,1,0,6,0,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158455 : Forces 14 118 14 [3,1,13,6,0,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158456 : Forces 14 118 14 [3,1,0,6,13,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158457 : Forces 14 118 14 [3,1,0,6,0,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step128346 : Forces 14 118 13 [3,1,0,6,0,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158455⟩, True.intro⟩, step158456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128347 : Forces 14 118 13 [3,1,0,6,0,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80285 : Forces 14 118 12 [3,1,0,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128344⟩, True.intro⟩, step128345⟩, True.intro⟩, step128346⟩, True.intro⟩, True.intro⟩, step128347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128348 : Forces 14 118 13 [3,1,0,6,0,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128349 : Forces 14 118 13 [3,1,12,6,0,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128350 : Forces 14 118 13 [3,1,0,6,12,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158458 : Forces 14 118 14 [3,1,0,6,0,12,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158459 : Forces 14 118 14 [3,1,13,6,0,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158460 : Forces 14 118 14 [3,1,0,6,13,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158461 : Forces 14 118 14 [3,1,0,6,0,12,11,8,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step128351 : Forces 14 118 13 [3,1,0,6,0,12,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158459⟩, True.intro⟩, step158460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128352 : Forces 14 118 13 [3,1,0,6,0,0,11,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step80286 : Forces 14 118 12 [3,1,0,6,0,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128349⟩, True.intro⟩, step128350⟩, step128351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80287 : Forces 14 118 12 [3,1,0,6,0,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step41979 : Forces 14 118 11 [3,1,0,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80283⟩, True.intro⟩, step80284⟩, step80285⟩, step80286⟩, True.intro⟩, True.intro⟩, step80287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41980 : Forces 14 118 11 [3,1,0,6,0,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b2d282a9a2394834518828c2),(1,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step22374 : Forces 14 118 10 [3,1,0,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step41974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41975⟩, True.intro⟩, step41976⟩, step41977⟩, step41978⟩, True.intro⟩, step41979⟩, step41980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12118 : Forces 14 118 9 [3,1,0,6,0,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22368⟩, True.intro⟩, step22369⟩, step22370⟩, step22371⟩, True.intro⟩, step22372⟩, step22373⟩, step22374⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
