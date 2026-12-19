import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38576 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73257 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step73258 : Forces 14 118 12 [1,6,10,9,11,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step120360 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step120361 : Forces 14 118 13 [1,6,10,9,12,4,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step154310 : Forces 14 118 14 [1,6,10,9,0,4,11,12,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a3911ca40c51852882942),(2,p 0xdb6529229481e3148),(2,p 0x6ca528314a)] ?_
  decide +kernel

theorem step154311 : Forces 14 118 14 [1,6,10,9,13,4,11,12,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step170427 : Forces 14 118 15 [1,6,10,9,0,4,11,12,8,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step170428 : Forces 14 118 15 [1,6,10,9,14,4,11,12,8,13,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step170429 : Forces 14 118 15 [1,6,10,9,0,4,11,12,8,13,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step154312 : Forces 14 118 14 [1,6,10,9,0,4,11,12,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step170427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154313 : Forces 14 118 14 [1,6,10,9,0,4,11,12,8,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120362 : Forces 14 118 13 [1,6,10,9,0,4,11,12,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step154310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154312⟩, step154313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154314 : Forces 14 118 14 [1,6,10,9,0,4,11,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154315 : Forces 14 118 14 [1,6,10,9,13,4,11,0,8,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step170430 : Forces 14 118 15 [1,6,10,9,0,4,11,13,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step170431 : Forces 14 118 15 [1,6,10,9,14,4,11,13,8,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step170432 : Forces 14 118 15 [1,6,10,9,0,4,11,13,8,12,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step154316 : Forces 14 118 14 [1,6,10,9,0,4,11,13,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step170430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154317 : Forces 14 118 14 [1,6,10,9,0,4,11,0,8,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120363 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step154314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154315⟩, True.intro⟩, True.intro⟩, step154316⟩, True.intro⟩, True.intro⟩, step154317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120364 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73259 : Forces 14 118 12 [1,6,10,9,0,4,11,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120361⟩, True.intro⟩, True.intro⟩, step120362⟩, True.intro⟩, step120363⟩, step120364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73260 : Forces 14 118 12 [1,6,10,9,0,4,0,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step73261 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step73262 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38577 : Forces 14 118 11 [1,6,10,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73258⟩, True.intro⟩, step73259⟩, step73260⟩, True.intro⟩, step73261⟩, step73262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38578 : Forces 14 118 11 [1,6,0,9,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step73263 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120365 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step120366 : Forces 14 118 13 [1,6,11,9,12,4,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step120367 : Forces 14 118 13 [1,6,11,9,0,4,10,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120368 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120369 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73264 : Forces 14 118 12 [1,6,11,9,0,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120366⟩, True.intro⟩, True.intro⟩, step120367⟩, True.intro⟩, step120368⟩, step120369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73265 : Forces 14 118 12 [1,6,0,9,11,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x36d9aa497290714830941442083c618830c2),(476,p 0x1b6cd524a928389418420a34418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step120370 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120371 : Forces 14 118 13 [1,6,12,9,0,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120372 : Forces 14 118 13 [1,6,0,9,12,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154318 : Forces 14 118 14 [1,6,0,9,0,4,10,11,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154319 : Forces 14 118 14 [1,6,13,9,0,4,10,11,8,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154320 : Forces 14 118 14 [1,6,0,9,13,4,10,11,8,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step154321 : Forces 14 118 14 [1,6,0,9,0,4,10,11,8,12,13,3,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step120373 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step154318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154319⟩, True.intro⟩, step154320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154322 : Forces 14 118 14 [1,6,0,9,0,4,10,11,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step154323 : Forces 14 118 14 [1,6,13,9,0,4,10,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step154324 : Forces 14 118 14 [1,6,0,9,13,4,10,11,8,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154325 : Forces 14 118 14 [1,6,0,9,0,4,10,11,8,13,12,3,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step120374 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step154322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154323⟩, True.intro⟩, step154324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73266 : Forces 14 118 12 [1,6,0,9,0,4,10,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120371⟩, True.intro⟩, step120372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120373⟩, step120374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120375 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120376 : Forces 14 118 13 [1,6,12,9,0,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120377 : Forces 14 118 13 [1,6,0,9,12,4,10,0,8,11,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154326 : Forces 14 118 14 [1,6,0,9,0,4,10,12,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154327 : Forces 14 118 14 [1,6,13,9,0,4,10,12,8,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154328 : Forces 14 118 14 [1,6,0,9,13,4,10,12,8,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step154329 : Forces 14 118 14 [1,6,0,9,0,4,10,12,8,11,13,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step120378 : Forces 14 118 13 [1,6,0,9,0,4,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step154326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154327⟩, True.intro⟩, step154328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120379 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73267 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120376⟩, True.intro⟩, step120377⟩, True.intro⟩, True.intro⟩, step120378⟩, True.intro⟩, True.intro⟩, step120379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73268 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38579 : Forces 14 118 11 [1,6,0,9,0,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73264⟩, True.intro⟩, step73265⟩, True.intro⟩, True.intro⟩, step73266⟩, True.intro⟩, step73267⟩, step73268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73269 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73270 : Forces 14 118 12 [1,6,11,9,0,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step73271 : Forces 14 118 12 [1,6,0,9,11,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step120380 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120381 : Forces 14 118 13 [1,6,12,9,0,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120382 : Forces 14 118 13 [1,6,0,9,12,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154330 : Forces 14 118 14 [1,6,0,9,0,4,11,10,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154331 : Forces 14 118 14 [1,6,13,9,0,4,11,10,8,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154332 : Forces 14 118 14 [1,6,0,9,13,4,11,10,8,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step154333 : Forces 14 118 14 [1,6,0,9,0,4,11,10,8,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step120383 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step154330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154331⟩, True.intro⟩, step154332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120384 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73272 : Forces 14 118 12 [1,6,0,9,0,4,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120381⟩, True.intro⟩, step120382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120383⟩, step120384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120385 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120386 : Forces 14 118 13 [1,6,12,9,0,4,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120387 : Forces 14 118 13 [1,6,0,9,12,4,0,10,8,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154334 : Forces 14 118 14 [1,6,0,9,0,4,12,10,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154335 : Forces 14 118 14 [1,6,13,9,0,4,12,10,8,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154336 : Forces 14 118 14 [1,6,0,9,13,4,12,10,8,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step154337 : Forces 14 118 14 [1,6,0,9,0,4,12,10,8,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step120388 : Forces 14 118 13 [1,6,0,9,0,4,12,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step154334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154335⟩, True.intro⟩, step154336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120389 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,11,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73273 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120386⟩, True.intro⟩, step120387⟩, True.intro⟩, step120388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120390 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120391 : Forces 14 118 13 [1,6,12,9,0,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120392 : Forces 14 118 13 [1,6,0,9,12,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step120393 : Forces 14 118 13 [1,6,0,9,0,4,12,10,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120394 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73274 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step120390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120391⟩, True.intro⟩, step120392⟩, True.intro⟩, step120393⟩, True.intro⟩, True.intro⟩, step120394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38580 : Forces 14 118 11 [1,6,0,9,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73270⟩, True.intro⟩, step73271⟩, True.intro⟩, step73272⟩, True.intro⟩, True.intro⟩, step73273⟩, step73274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73275 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73276 : Forces 14 118 12 [1,6,11,9,0,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step73277 : Forces 14 118 12 [1,6,0,9,11,4,0,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120395 : Forces 14 118 13 [1,6,0,9,0,4,11,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120396 : Forces 14 118 13 [1,6,12,9,0,4,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120397 : Forces 14 118 13 [1,6,0,9,12,4,11,0,8,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154338 : Forces 14 118 14 [1,6,0,9,0,4,11,12,8,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154339 : Forces 14 118 14 [1,6,13,9,0,4,11,12,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step154340 : Forces 14 118 14 [1,6,0,9,13,4,11,12,8,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xd9ab50d5a45ad03c618830c2),(469,p 0x6cd5a86ad234518828c2),(469,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step154341 : Forces 14 118 14 [1,6,0,9,0,4,11,12,8,10,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120398 : Forces 14 118 13 [1,6,0,9,0,4,11,12,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step154338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154339⟩, True.intro⟩, step154340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120399 : Forces 14 118 13 [1,6,0,9,0,4,11,0,8,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73278 : Forces 14 118 12 [1,6,0,9,0,4,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120396⟩, True.intro⟩, step120397⟩, True.intro⟩, True.intro⟩, step120398⟩, True.intro⟩, True.intro⟩, step120399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120400 : Forces 14 118 13 [1,6,0,9,0,4,0,11,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120401 : Forces 14 118 13 [1,6,12,9,0,4,0,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120402 : Forces 14 118 13 [1,6,0,9,12,4,0,11,8,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154342 : Forces 14 118 14 [1,6,0,9,0,4,12,11,8,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154343 : Forces 14 118 14 [1,6,13,9,0,4,12,11,8,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step154344 : Forces 14 118 14 [1,6,0,9,13,4,12,11,8,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step154345 : Forces 14 118 14 [1,6,0,9,0,4,12,11,8,10,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120403 : Forces 14 118 13 [1,6,0,9,0,4,12,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step154342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154343⟩, True.intro⟩, step154344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120404 : Forces 14 118 13 [1,6,0,9,0,4,0,11,8,10,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73279 : Forces 14 118 12 [1,6,0,9,0,4,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120401⟩, True.intro⟩, step120402⟩, True.intro⟩, step120403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73280 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,10,11,3,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step38581 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step73275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73276⟩, True.intro⟩, step73277⟩, True.intro⟩, step73278⟩, step73279⟩, True.intro⟩, True.intro⟩, step73280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73281 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73282 : Forces 14 118 12 [1,6,11,9,0,4,0,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step73283 : Forces 14 118 12 [1,6,0,9,11,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73284 : Forces 14 118 12 [1,6,0,9,0,4,11,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step120405 : Forces 14 118 13 [1,6,0,9,0,4,0,11,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120406 : Forces 14 118 13 [1,6,12,9,0,4,0,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170433 : Forces 14 118 15 [1,6,0,9,12,4,0,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step170434 : Forces 14 118 15 [1,6,14,9,12,4,0,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step170435 : Forces 14 118 15 [1,6,0,9,12,4,14,11,8,0,10,3,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step170436 : Forces 14 118 15 [1,6,0,9,12,4,0,11,8,14,10,3,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730939439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step154346 : Forces 14 118 14 [1,6,0,9,12,4,0,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step170433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170435⟩, True.intro⟩, True.intro⟩, step170436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120407 : Forces 14 118 13 [1,6,0,9,12,4,0,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154346
  decide +kernel

theorem step170437 : Forces 14 118 15 [1,6,0,9,0,4,12,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170438 : Forces 14 118 15 [1,6,14,9,0,4,12,11,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step170439 : Forces 14 118 15 [1,6,0,9,14,4,12,11,8,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step170440 : Forces 14 118 15 [1,6,0,9,0,4,12,11,8,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step154347 : Forces 14 118 14 [1,6,0,9,0,4,12,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step170437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170438⟩, True.intro⟩, step170439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120408 : Forces 14 118 13 [1,6,0,9,0,4,12,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154347
  decide +kernel

theorem step120409 : Forces 14 118 13 [1,6,0,9,0,4,0,11,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73285 : Forces 14 118 12 [1,6,0,9,0,4,0,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step120405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120406⟩, True.intro⟩, step120407⟩, True.intro⟩, step120408⟩, True.intro⟩, True.intro⟩, step120409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73286 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,11,10,3,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step38582 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step73281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73282⟩, True.intro⟩, step73283⟩, True.intro⟩, step73284⟩, step73285⟩, True.intro⟩, step73286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20739 : Forces 14 118 10 [1,6,0,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step38576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38577⟩, True.intro⟩, step38578⟩, True.intro⟩, step38579⟩, step38580⟩, True.intro⟩, step38581⟩, step38582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38583 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step73287 : Forces 14 118 12 [1,6,10,0,9,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step73288 : Forces 14 118 12 [1,6,10,11,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step73289 : Forces 14 118 12 [1,6,10,0,9,4,11,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step120410 : Forces 14 118 13 [1,6,10,0,9,4,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120411 : Forces 14 118 13 [1,6,10,12,9,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120412 : Forces 14 118 13 [1,6,10,0,9,4,12,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step120413 : Forces 14 118 13 [1,6,10,0,9,4,0,11,8,12,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step120414 : Forces 14 118 13 [1,6,10,0,9,4,0,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73290 : Forces 14 118 12 [1,6,10,0,9,4,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step120410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120411⟩, True.intro⟩, True.intro⟩, step120412⟩, True.intro⟩, True.intro⟩, step120413⟩, step120414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120415 : Forces 14 118 13 [1,6,10,0,9,4,0,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120416 : Forces 14 118 13 [1,6,10,12,9,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120417 : Forces 14 118 13 [1,6,10,0,9,4,12,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step120418 : Forces 14 118 13 [1,6,10,0,9,4,0,12,8,11,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step120419 : Forces 14 118 13 [1,6,10,0,9,4,0,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73291 : Forces 14 118 12 [1,6,10,0,9,4,0,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120416⟩, True.intro⟩, True.intro⟩, step120417⟩, step120418⟩, True.intro⟩, True.intro⟩, step120419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73292 : Forces 14 118 12 [1,6,10,0,9,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38584 : Forces 14 118 11 [1,6,10,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73288⟩, True.intro⟩, True.intro⟩, step73289⟩, step73290⟩, True.intro⟩, step73291⟩, step73292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38585 : Forces 14 118 11 [1,6,0,10,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step73293 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step73294 : Forces 14 118 12 [1,6,11,0,9,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step73295 : Forces 14 118 12 [1,6,0,11,9,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x36d9aa497290714830941442083c618830c2),(476,p 0x1b6cd524a928389418420a34418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step73296 : Forces 14 118 12 [1,6,0,0,9,4,10,11,8,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step120420 : Forces 14 118 13 [1,6,0,0,9,4,10,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120421 : Forces 14 118 13 [1,6,12,0,9,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120422 : Forces 14 118 13 [1,6,0,12,9,4,10,0,8,11,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120423 : Forces 14 118 13 [1,6,0,0,9,4,10,12,8,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120424 : Forces 14 118 13 [1,6,0,0,9,4,10,0,8,11,12,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step73297 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step120420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120421⟩, step120422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120423⟩, True.intro⟩, True.intro⟩, step120424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73298 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38586 : Forces 14 118 11 [1,6,0,0,9,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73294⟩, step73295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73296⟩, True.intro⟩, step73297⟩, step73298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73299 : Forces 14 118 12 [1,6,0,0,9,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step73300 : Forces 14 118 12 [1,6,11,0,9,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step73301 : Forces 14 118 12 [1,6,0,11,9,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step73302 : Forces 14 118 12 [1,6,0,0,9,4,11,10,8,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step73303 : Forces 14 118 12 [1,6,0,0,9,4,0,10,8,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step120425 : Forces 14 118 13 [1,6,0,0,9,4,0,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step120426 : Forces 14 118 13 [1,6,12,0,9,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120427 : Forces 14 118 13 [1,6,0,12,9,4,0,10,8,0,11,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step120428 : Forces 14 118 13 [1,6,0,0,9,4,12,10,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120429 : Forces 14 118 13 [1,6,0,0,9,4,0,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step73304 : Forces 14 118 12 [1,6,0,0,9,4,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step120425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120426⟩, step120427⟩, True.intro⟩, True.intro⟩, step120428⟩, True.intro⟩, True.intro⟩, step120429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38587 : Forces 14 118 11 [1,6,0,0,9,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73300⟩, step73301⟩, True.intro⟩, True.intro⟩, step73302⟩, True.intro⟩, True.intro⟩, step73303⟩, step73304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73305 : Forces 14 118 12 [1,6,0,0,9,4,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step73306 : Forces 14 118 12 [1,6,11,0,9,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step73307 : Forces 14 118 12 [1,6,0,11,9,4,0,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120430 : Forces 14 118 13 [1,6,0,0,9,4,11,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step120431 : Forces 14 118 13 [1,6,12,0,9,4,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120432 : Forces 14 118 13 [1,6,0,12,9,4,11,0,8,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120433 : Forces 14 118 13 [1,6,0,0,9,4,11,12,8,10,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120434 : Forces 14 118 13 [1,6,0,0,9,4,11,0,8,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73308 : Forces 14 118 12 [1,6,0,0,9,4,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step120430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120431⟩, step120432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120433⟩, True.intro⟩, True.intro⟩, step120434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73309 : Forces 14 118 12 [1,6,0,0,9,4,0,11,8,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73310 : Forces 14 118 12 [1,6,0,0,9,4,0,0,8,10,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x6d524e612728f34618830c2),(1,p 0x4d120e60e728d2c318818c2),(1,p 0x4d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38588 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step73305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73306⟩, step73307⟩, True.intro⟩, True.intro⟩, step73308⟩, step73309⟩, True.intro⟩, True.intro⟩, step73310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38589 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20740 : Forces 14 118 10 [1,6,0,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step38583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38584⟩, step38585⟩, True.intro⟩, True.intro⟩, step38586⟩, step38587⟩, True.intro⟩, step38588⟩, step38589⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
