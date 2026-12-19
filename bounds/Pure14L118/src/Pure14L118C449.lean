import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32169 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step60000 : Forces 14 118 12 [1,3,10,0,0,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step103268 : Forces 14 118 13 [1,3,10,11,0,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103269 : Forces 14 118 13 [1,3,10,11,12,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step176381 : Forces 14 118 16 [1,3,10,11,0,6,12,0,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step176382 : Forces 14 118 16 [1,3,10,11,15,6,12,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step182387 : Forces 14 118 17 [1,3,10,11,0,6,12,15,8,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182388 : Forces 14 118 17 [1,3,10,11,16,6,12,15,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step182389 : Forces 14 118 17 [1,3,10,11,0,6,12,15,8,9,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176383 : Forces 14 118 16 [1,3,10,11,0,6,12,15,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step182387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176384 : Forces 14 118 16 [1,3,10,11,0,6,12,0,8,9,15,5,2] [] Required := by
  refine collision 1 4 9 11 24 ?_
  decide +kernel

theorem step166016 : Forces 14 118 15 [1,3,10,11,0,6,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176382⟩, True.intro⟩, True.intro⟩, step176383⟩, True.intro⟩, True.intro⟩, step176384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143478 : Forces 14 118 14 [1,3,10,11,0,6,12,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166016
  decide +kernel

theorem step103270 : Forces 14 118 13 [1,3,10,11,0,6,12,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143478
  decide +kernel

theorem step176385 : Forces 14 118 16 [1,3,10,11,0,6,0,12,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176386 : Forces 14 118 16 [1,3,10,11,15,6,0,12,8,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step176387 : Forces 14 118 16 [1,3,10,11,0,6,15,12,8,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step176388 : Forces 14 118 16 [1,3,10,11,0,6,0,12,8,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166017 : Forces 14 118 15 [1,3,10,11,0,6,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176386⟩, True.intro⟩, step176387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143479 : Forces 14 118 14 [1,3,10,11,0,6,0,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166017
  decide +kernel

theorem step103271 : Forces 14 118 13 [1,3,10,11,0,6,0,12,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143479
  decide +kernel

theorem step103272 : Forces 14 118 13 [1,3,10,11,0,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60001 : Forces 14 118 12 [1,3,10,11,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103269⟩, True.intro⟩, step103270⟩, step103271⟩, True.intro⟩, True.intro⟩, step103272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60002 : Forces 14 118 12 [1,3,10,0,11,6,0,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60003 : Forces 14 118 12 [1,3,10,0,0,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103273 : Forces 14 118 13 [1,3,10,0,0,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176389 : Forces 14 118 16 [1,3,10,12,0,6,0,11,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182390 : Forces 14 118 17 [1,3,10,12,15,6,0,11,8,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182391 : Forces 14 118 17 [1,3,10,12,15,6,16,11,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step182392 : Forces 14 118 17 [1,3,10,12,15,6,0,11,8,9,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176390 : Forces 14 118 16 [1,3,10,12,15,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step182390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176391 : Forces 14 118 16 [1,3,10,12,0,6,15,11,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step176392 : Forces 14 118 16 [1,3,10,12,0,6,0,11,8,9,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step166018 : Forces 14 118 15 [1,3,10,12,0,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176390⟩, True.intro⟩, step176391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143480 : Forces 14 118 14 [1,3,10,12,0,6,0,11,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166018
  decide +kernel

theorem step103274 : Forces 14 118 13 [1,3,10,12,0,6,0,11,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143480
  decide +kernel

theorem step103275 : Forces 14 118 13 [1,3,10,0,12,6,0,11,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step103276 : Forces 14 118 13 [1,3,10,0,0,6,12,11,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step103277 : Forces 14 118 13 [1,3,10,0,0,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60004 : Forces 14 118 12 [1,3,10,0,0,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103274⟩, step103275⟩, True.intro⟩, step103276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60005 : Forces 14 118 12 [1,3,10,0,0,6,0,0,8,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e68841842082102)] ?_
  decide +kernel

theorem step32170 : Forces 14 118 11 [1,3,10,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60001⟩, step60002⟩, True.intro⟩, step60003⟩, step60004⟩, True.intro⟩, True.intro⟩, step60005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60006 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step103278 : Forces 14 118 13 [1,3,11,10,0,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103279 : Forces 14 118 13 [1,3,11,10,12,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step143481 : Forces 14 118 14 [1,3,11,10,0,6,12,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143482 : Forces 14 118 14 [1,3,11,10,13,6,12,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step143483 : Forces 14 118 14 [1,3,11,10,0,6,12,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step143484 : Forces 14 118 14 [1,3,11,10,0,6,12,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103280 : Forces 14 118 13 [1,3,11,10,0,6,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143482⟩, True.intro⟩, True.intro⟩, step143483⟩, True.intro⟩, True.intro⟩, step143484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143485 : Forces 14 118 14 [1,3,11,10,0,6,0,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143486 : Forces 14 118 14 [1,3,11,10,13,6,0,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143487 : Forces 14 118 14 [1,3,11,10,0,6,13,12,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step143488 : Forces 14 118 14 [1,3,11,10,0,6,0,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103281 : Forces 14 118 13 [1,3,11,10,0,6,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143486⟩, True.intro⟩, step143487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103282 : Forces 14 118 13 [1,3,11,10,0,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60007 : Forces 14 118 12 [1,3,11,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103279⟩, True.intro⟩, step103280⟩, step103281⟩, True.intro⟩, True.intro⟩, step103282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60008 : Forces 14 118 12 [1,3,0,10,11,6,0,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60009 : Forces 14 118 12 [1,3,0,10,0,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103283 : Forces 14 118 13 [1,3,0,10,0,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143489 : Forces 14 118 14 [1,3,12,10,0,6,0,11,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143490 : Forces 14 118 14 [1,3,12,10,13,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143491 : Forces 14 118 14 [1,3,12,10,0,6,13,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143492 : Forces 14 118 14 [1,3,12,10,0,6,0,11,8,9,13,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step103284 : Forces 14 118 13 [1,3,12,10,0,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143490⟩, True.intro⟩, step143491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103285 : Forces 14 118 13 [1,3,0,10,12,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step143493 : Forces 14 118 14 [1,3,0,10,0,6,12,11,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143494 : Forces 14 118 14 [1,3,13,10,0,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143495 : Forces 14 118 14 [1,3,0,10,13,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143496 : Forces 14 118 14 [1,3,0,10,0,6,12,11,8,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103286 : Forces 14 118 13 [1,3,0,10,0,6,12,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143494⟩, True.intro⟩, step143495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103287 : Forces 14 118 13 [1,3,0,10,0,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60010 : Forces 14 118 12 [1,3,0,10,0,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103284⟩, True.intro⟩, step103285⟩, True.intro⟩, step103286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60011 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32171 : Forces 14 118 11 [1,3,0,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60007⟩, True.intro⟩, step60008⟩, True.intro⟩, step60009⟩, step60010⟩, True.intro⟩, True.intro⟩, step60011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60012 : Forces 14 118 12 [1,3,0,0,10,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step103288 : Forces 14 118 13 [1,3,11,0,10,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step103289 : Forces 14 118 13 [1,3,11,12,10,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step103290 : Forces 14 118 13 [1,3,11,0,10,6,12,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step143497 : Forces 14 118 14 [1,3,11,0,10,6,0,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143498 : Forces 14 118 14 [1,3,11,13,10,6,0,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143499 : Forces 14 118 14 [1,3,11,0,10,6,13,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143500 : Forces 14 118 14 [1,3,11,0,10,6,0,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103291 : Forces 14 118 13 [1,3,11,0,10,6,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143498⟩, True.intro⟩, True.intro⟩, step143499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103292 : Forces 14 118 13 [1,3,11,0,10,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60013 : Forces 14 118 12 [1,3,11,0,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103289⟩, True.intro⟩, True.intro⟩, step103290⟩, step103291⟩, True.intro⟩, True.intro⟩, step103292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103293 : Forces 14 118 13 [1,3,0,11,10,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103294 : Forces 14 118 13 [1,3,12,11,10,6,0,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143501 : Forces 14 118 14 [1,3,0,11,10,6,12,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143502 : Forces 14 118 14 [1,3,13,11,10,6,12,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143503 : Forces 14 118 14 [1,3,0,11,10,6,12,13,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143504 : Forces 14 118 14 [1,3,0,11,10,6,12,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103295 : Forces 14 118 13 [1,3,0,11,10,6,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143503⟩, True.intro⟩, True.intro⟩, step143504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103296 : Forces 14 118 13 [1,3,0,11,10,6,0,12,8,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103297 : Forces 14 118 13 [1,3,0,11,10,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60014 : Forces 14 118 12 [1,3,0,11,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103295⟩, step103296⟩, True.intro⟩, True.intro⟩, step103297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60015 : Forces 14 118 12 [1,3,0,0,10,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103298 : Forces 14 118 13 [1,3,0,0,10,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103299 : Forces 14 118 13 [1,3,12,0,10,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103300 : Forces 14 118 13 [1,3,0,12,10,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step103301 : Forces 14 118 13 [1,3,0,0,10,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103302 : Forces 14 118 13 [1,3,0,0,10,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60016 : Forces 14 118 12 [1,3,0,0,10,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103299⟩, step103300⟩, True.intro⟩, True.intro⟩, step103301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60017 : Forces 14 118 12 [1,3,0,0,10,6,0,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32172 : Forces 14 118 11 [1,3,0,0,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60013⟩, step60014⟩, True.intro⟩, True.intro⟩, step60015⟩, step60016⟩, True.intro⟩, True.intro⟩, step60017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60018 : Forces 14 118 12 [1,3,0,0,0,6,10,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step103303 : Forces 14 118 13 [1,3,11,0,0,6,10,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step143505 : Forces 14 118 14 [1,3,11,12,0,6,10,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143506 : Forces 14 118 14 [1,3,11,12,13,6,10,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step143507 : Forces 14 118 14 [1,3,11,12,0,6,10,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step143508 : Forces 14 118 14 [1,3,11,12,0,6,10,0,8,9,13,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step103304 : Forces 14 118 13 [1,3,11,12,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143506⟩, True.intro⟩, True.intro⟩, step143507⟩, True.intro⟩, True.intro⟩, step143508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103305 : Forces 14 118 13 [1,3,11,0,12,6,10,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step143509 : Forces 14 118 14 [1,3,11,0,0,6,10,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step143510 : Forces 14 118 14 [1,3,11,13,0,6,10,12,8,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step143511 : Forces 14 118 14 [1,3,11,0,13,6,10,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143512 : Forces 14 118 14 [1,3,11,0,0,6,10,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103306 : Forces 14 118 13 [1,3,11,0,0,6,10,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143510⟩, step143511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103307 : Forces 14 118 13 [1,3,11,0,0,6,10,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60019 : Forces 14 118 12 [1,3,11,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103304⟩, step103305⟩, True.intro⟩, True.intro⟩, step103306⟩, True.intro⟩, True.intro⟩, step103307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103308 : Forces 14 118 13 [1,3,0,11,0,6,10,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103309 : Forces 14 118 13 [1,3,12,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143513 : Forces 14 118 14 [1,3,0,11,12,6,10,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143514 : Forces 14 118 14 [1,3,13,11,12,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143515 : Forces 14 118 14 [1,3,0,11,12,6,10,13,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step143516 : Forces 14 118 14 [1,3,0,11,12,6,10,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103310 : Forces 14 118 13 [1,3,0,11,12,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143515⟩, True.intro⟩, True.intro⟩, step143516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143517 : Forces 14 118 14 [1,3,0,11,0,6,10,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143518 : Forces 14 118 14 [1,3,13,11,0,6,10,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143519 : Forces 14 118 14 [1,3,0,11,13,6,10,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143520 : Forces 14 118 14 [1,3,0,11,0,6,10,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103311 : Forces 14 118 13 [1,3,0,11,0,6,10,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143518⟩, True.intro⟩, step143519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103312 : Forces 14 118 13 [1,3,0,11,0,6,10,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60020 : Forces 14 118 12 [1,3,0,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103309⟩, True.intro⟩, step103310⟩, True.intro⟩, True.intro⟩, step103311⟩, True.intro⟩, True.intro⟩, step103312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60021 : Forces 14 118 12 [1,3,0,0,11,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step103313 : Forces 14 118 13 [1,3,0,0,0,6,10,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step103314 : Forces 14 118 13 [1,3,12,0,0,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143521 : Forces 14 118 14 [1,3,0,12,0,6,10,11,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143522 : Forces 14 118 14 [1,3,13,12,0,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143523 : Forces 14 118 14 [1,3,0,12,13,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143524 : Forces 14 118 14 [1,3,0,12,0,6,10,11,8,9,13,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step103315 : Forces 14 118 13 [1,3,0,12,0,6,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step143521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143522⟩, True.intro⟩, step143523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103316 : Forces 14 118 13 [1,3,0,0,12,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103317 : Forces 14 118 13 [1,3,0,0,0,6,10,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60022 : Forces 14 118 12 [1,3,0,0,0,6,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103314⟩, step103315⟩, step103316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60023 : Forces 14 118 12 [1,3,0,0,0,6,10,0,8,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32173 : Forces 14 118 11 [1,3,0,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60019⟩, step60020⟩, step60021⟩, True.intro⟩, True.intro⟩, step60022⟩, True.intro⟩, True.intro⟩, step60023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60024 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step103318 : Forces 14 118 13 [1,3,11,0,0,6,0,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step103319 : Forces 14 118 13 [1,3,11,12,0,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103320 : Forces 14 118 13 [1,3,11,0,12,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103321 : Forces 14 118 13 [1,3,11,0,0,6,12,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103322 : Forces 14 118 13 [1,3,11,0,0,6,0,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60025 : Forces 14 118 12 [1,3,11,0,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103319⟩, step103320⟩, True.intro⟩, step103321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103323 : Forces 14 118 13 [1,3,0,11,0,6,0,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103324 : Forces 14 118 13 [1,3,12,11,0,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103325 : Forces 14 118 13 [1,3,0,11,12,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103326 : Forces 14 118 13 [1,3,0,11,0,6,12,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103327 : Forces 14 118 13 [1,3,0,11,0,6,0,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60026 : Forces 14 118 12 [1,3,0,11,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step103323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103324⟩, True.intro⟩, step103325⟩, True.intro⟩, step103326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60027 : Forces 14 118 12 [1,3,0,0,11,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60028 : Forces 14 118 12 [1,3,0,0,0,6,11,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step60029 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32174 : Forces 14 118 11 [1,3,0,0,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60025⟩, step60026⟩, step60027⟩, True.intro⟩, step60028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32175 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17406 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step32169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32170⟩, step32171⟩, step32172⟩, True.intro⟩, step32173⟩, step32174⟩, True.intro⟩, True.intro⟩, step32175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32176 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32177 : Forces 14 118 11 [1,3,10,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step60030 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step60031 : Forces 14 118 12 [1,3,11,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step103328 : Forces 14 118 13 [1,3,0,10,11,6,0,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103329 : Forces 14 118 13 [1,3,12,10,11,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143525 : Forces 14 118 14 [1,3,0,10,11,6,12,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step143526 : Forces 14 118 14 [1,3,13,10,11,6,12,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143527 : Forces 14 118 14 [1,3,0,10,11,6,12,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143528 : Forces 14 118 14 [1,3,0,10,11,6,12,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step103330 : Forces 14 118 13 [1,3,0,10,11,6,12,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143527⟩, True.intro⟩, step143528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143529 : Forces 14 118 14 [1,3,0,10,11,6,0,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143530 : Forces 14 118 14 [1,3,13,10,11,6,0,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176393 : Forces 14 118 16 [1,3,0,10,11,6,13,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176394 : Forces 14 118 16 [1,3,15,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step176395 : Forces 14 118 16 [1,3,0,10,11,6,13,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step166019 : Forces 14 118 15 [1,3,0,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143531 : Forces 14 118 14 [1,3,0,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166019
  decide +kernel

theorem step143532 : Forces 14 118 14 [1,3,0,10,11,6,0,12,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step103331 : Forces 14 118 13 [1,3,0,10,11,6,0,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143531⟩, True.intro⟩, True.intro⟩, step143532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103332 : Forces 14 118 13 [1,3,0,10,11,6,0,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step60032 : Forces 14 118 12 [1,3,0,10,11,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103330⟩, step103331⟩, True.intro⟩, step103332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103333 : Forces 14 118 13 [1,3,0,10,0,6,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103334 : Forces 14 118 13 [1,3,12,10,0,6,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143533 : Forces 14 118 14 [1,3,0,10,12,6,11,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step143534 : Forces 14 118 14 [1,3,13,10,12,6,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176396 : Forces 14 118 16 [1,3,0,10,12,6,11,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176397 : Forces 14 118 16 [1,3,15,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176398 : Forces 14 118 16 [1,3,0,10,12,6,11,13,8,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step166020 : Forces 14 118 15 [1,3,0,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143535 : Forces 14 118 14 [1,3,0,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166020
  decide +kernel

theorem step143536 : Forces 14 118 14 [1,3,0,10,12,6,11,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step103335 : Forces 14 118 13 [1,3,0,10,12,6,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143535⟩, True.intro⟩, step143536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143537 : Forces 14 118 14 [1,3,0,10,0,6,11,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143538 : Forces 14 118 14 [1,3,13,10,0,6,11,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143539 : Forces 14 118 14 [1,3,0,10,13,6,11,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step143540 : Forces 14 118 14 [1,3,0,10,0,6,11,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step103336 : Forces 14 118 13 [1,3,0,10,0,6,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143538⟩, True.intro⟩, step143539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103337 : Forces 14 118 13 [1,3,0,10,0,6,11,0,8,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60033 : Forces 14 118 12 [1,3,0,10,0,6,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103334⟩, True.intro⟩, step103335⟩, True.intro⟩, True.intro⟩, step103336⟩, True.intro⟩, step103337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103338 : Forces 14 118 13 [1,3,0,10,0,6,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103339 : Forces 14 118 13 [1,3,12,10,0,6,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143541 : Forces 14 118 14 [1,3,0,10,12,6,0,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143542 : Forces 14 118 14 [1,3,13,10,12,6,0,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143543 : Forces 14 118 14 [1,3,0,10,12,6,13,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143544 : Forces 14 118 14 [1,3,0,10,12,6,0,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step103340 : Forces 14 118 13 [1,3,0,10,12,6,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143543⟩, True.intro⟩, True.intro⟩, step143544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143545 : Forces 14 118 14 [1,3,0,10,0,6,12,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143546 : Forces 14 118 14 [1,3,13,10,0,6,12,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143547 : Forces 14 118 14 [1,3,0,10,13,6,12,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143548 : Forces 14 118 14 [1,3,0,10,0,6,12,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step103341 : Forces 14 118 13 [1,3,0,10,0,6,12,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143546⟩, True.intro⟩, step143547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103342 : Forces 14 118 13 [1,3,0,10,0,6,0,11,8,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step60034 : Forces 14 118 12 [1,3,0,10,0,6,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103339⟩, True.intro⟩, step103340⟩, True.intro⟩, step103341⟩, True.intro⟩, True.intro⟩, step103342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60035 : Forces 14 118 12 [1,3,0,10,0,6,0,0,8,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32178 : Forces 14 118 11 [1,3,0,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step60030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60031⟩, True.intro⟩, step60032⟩, True.intro⟩, step60033⟩, step60034⟩, True.intro⟩, step60035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32179 : Forces 14 118 11 [1,3,0,0,10,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step32180 : Forces 14 118 11 [1,3,0,0,0,6,10,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step60036 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step60037 : Forces 14 118 12 [1,3,11,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step103343 : Forces 14 118 13 [1,3,0,11,0,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103344 : Forces 14 118 13 [1,3,12,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step103345 : Forces 14 118 13 [1,3,0,11,12,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103346 : Forces 14 118 13 [1,3,0,11,0,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103347 : Forces 14 118 13 [1,3,0,11,0,6,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step60038 : Forces 14 118 12 [1,3,0,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103344⟩, True.intro⟩, step103345⟩, True.intro⟩, step103346⟩, True.intro⟩, True.intro⟩, step103347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103348 : Forces 14 118 13 [1,3,0,0,11,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103349 : Forces 14 118 13 [1,3,12,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143549 : Forces 14 118 14 [1,3,0,12,11,6,0,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143550 : Forces 14 118 14 [1,3,13,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step143551 : Forces 14 118 14 [1,3,0,12,11,6,13,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step143552 : Forces 14 118 14 [1,3,0,12,11,6,0,10,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step103350 : Forces 14 118 13 [1,3,0,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143551⟩, True.intro⟩, True.intro⟩, step143552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103351 : Forces 14 118 13 [1,3,0,0,11,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103352 : Forces 14 118 13 [1,3,0,0,11,6,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step60039 : Forces 14 118 12 [1,3,0,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103349⟩, step103350⟩, True.intro⟩, True.intro⟩, step103351⟩, True.intro⟩, True.intro⟩, step103352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103353 : Forces 14 118 13 [1,3,0,0,0,6,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103354 : Forces 14 118 13 [1,3,12,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step143553 : Forces 14 118 14 [1,3,0,12,0,6,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143554 : Forces 14 118 14 [1,3,13,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176399 : Forces 14 118 16 [1,3,0,12,13,6,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176400 : Forces 14 118 16 [1,3,15,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176401 : Forces 14 118 16 [1,3,0,12,13,6,11,10,8,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step166021 : Forces 14 118 15 [1,3,0,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143555 : Forces 14 118 14 [1,3,0,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166021
  decide +kernel

theorem step143556 : Forces 14 118 14 [1,3,0,12,0,6,11,10,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step103355 : Forces 14 118 13 [1,3,0,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step143553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143554⟩, True.intro⟩, step143555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103356 : Forces 14 118 13 [1,3,0,0,12,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103357 : Forces 14 118 13 [1,3,0,0,0,6,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step60040 : Forces 14 118 12 [1,3,0,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103354⟩, step103355⟩, step103356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60041 : Forces 14 118 12 [1,3,0,0,0,6,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32181 : Forces 14 118 11 [1,3,0,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step60036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60037⟩, step60038⟩, step60039⟩, True.intro⟩, step60040⟩, True.intro⟩, True.intro⟩, step60041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32182 : Forces 14 118 11 [1,3,0,0,0,6,0,0,8,10,9,5,2] [] Required := by
  refine priced 9999 [(593,p 0xba649cc44f2c518828c2),(85,p 0xba649cc3cd2c418820c2),(169,p 0xaa649cc3cd24418820c2),(170,p 0x9a641cc3cd24418820c2),(169,p 0x9a239cc34b24318818c2),(424,p 0x9a239cc34b1c318818c2),(85,p 0x4c739c59218c6)] ?_
  decide +kernel

theorem step17407 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step32176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32177⟩, step32178⟩, step32179⟩, True.intro⟩, step32180⟩, step32181⟩, True.intro⟩, step32182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17408 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
