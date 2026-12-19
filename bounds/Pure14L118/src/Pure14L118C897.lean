import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39861 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76383 : Forces 14 118 12 [1,6,10,0,0,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step124228 : Forces 14 118 13 [1,6,10,11,0,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124229 : Forces 14 118 13 [1,6,10,11,12,9,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124230 : Forces 14 118 13 [1,6,10,11,0,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124231 : Forces 14 118 13 [1,6,10,11,0,9,0,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124232 : Forces 14 118 13 [1,6,10,11,0,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76384 : Forces 14 118 12 [1,6,10,11,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124229⟩, True.intro⟩, step124230⟩, True.intro⟩, step124231⟩, True.intro⟩, step124232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124233 : Forces 14 118 13 [1,6,10,0,11,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step156464 : Forces 14 118 14 [1,6,10,12,11,9,0,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156465 : Forces 14 118 14 [1,6,10,12,11,9,13,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step156466 : Forces 14 118 14 [1,6,10,12,11,9,0,4,13,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156467 : Forces 14 118 14 [1,6,10,12,11,9,0,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124234 : Forces 14 118 13 [1,6,10,12,11,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156465⟩, True.intro⟩, step156466⟩, True.intro⟩, step156467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124235 : Forces 14 118 13 [1,6,10,0,11,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124236 : Forces 14 118 13 [1,6,10,0,11,9,0,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124237 : Forces 14 118 13 [1,6,10,0,11,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76385 : Forces 14 118 12 [1,6,10,0,11,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124234⟩, True.intro⟩, True.intro⟩, step124235⟩, True.intro⟩, step124236⟩, True.intro⟩, step124237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124238 : Forces 14 118 13 [1,6,10,0,0,9,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step124239 : Forces 14 118 13 [1,6,10,12,0,9,11,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c4462902946),(834,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step156468 : Forces 14 118 14 [1,6,10,0,12,9,11,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156469 : Forces 14 118 14 [1,6,10,13,12,9,11,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step156470 : Forces 14 118 14 [1,6,10,0,12,9,11,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156471 : Forces 14 118 14 [1,6,10,0,12,9,11,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124240 : Forces 14 118 13 [1,6,10,0,12,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156470⟩, True.intro⟩, step156471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124241 : Forces 14 118 13 [1,6,10,0,0,9,11,4,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124242 : Forces 14 118 13 [1,6,10,0,0,9,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76386 : Forces 14 118 12 [1,6,10,0,0,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124239⟩, step124240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124241⟩, True.intro⟩, step124242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124243 : Forces 14 118 13 [1,6,10,0,0,9,0,4,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step156472 : Forces 14 118 14 [1,6,10,12,0,9,0,4,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step156473 : Forces 14 118 14 [1,6,10,12,13,9,0,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step156474 : Forces 14 118 14 [1,6,10,12,0,9,13,4,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step156475 : Forces 14 118 14 [1,6,10,12,0,9,0,4,11,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124244 : Forces 14 118 13 [1,6,10,12,0,9,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step156472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156473⟩, True.intro⟩, step156474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124245 : Forces 14 118 13 [1,6,10,0,12,9,0,4,11,8,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124246 : Forces 14 118 13 [1,6,10,0,0,9,12,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124247 : Forces 14 118 13 [1,6,10,0,0,9,0,4,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76387 : Forces 14 118 12 [1,6,10,0,0,9,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step124243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124244⟩, step124245⟩, True.intro⟩, step124246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76388 : Forces 14 118 12 [1,6,10,0,0,9,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39862 : Forces 14 118 11 [1,6,10,0,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76384⟩, step76385⟩, True.intro⟩, step76386⟩, True.intro⟩, step76387⟩, True.intro⟩, step76388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76389 : Forces 14 118 12 [1,6,0,10,0,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124248 : Forces 14 118 13 [1,6,11,10,0,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124249 : Forces 14 118 13 [1,6,11,10,12,9,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124250 : Forces 14 118 13 [1,6,11,10,0,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step124251 : Forces 14 118 13 [1,6,11,10,0,9,0,4,12,8,0,3,2] [] Required := by
  refine priced 10003 [(469,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(625,p 0xd9ab51320e61a3148),(156,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step124252 : Forces 14 118 13 [1,6,11,10,0,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76390 : Forces 14 118 12 [1,6,11,10,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124249⟩, True.intro⟩, step124250⟩, True.intro⟩, step124251⟩, True.intro⟩, step124252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124253 : Forces 14 118 13 [1,6,0,10,11,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124254 : Forces 14 118 13 [1,6,12,10,11,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124255 : Forces 14 118 13 [1,6,0,10,11,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124256 : Forces 14 118 13 [1,6,0,10,11,9,0,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124257 : Forces 14 118 13 [1,6,0,10,11,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76391 : Forces 14 118 12 [1,6,0,10,11,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124255⟩, True.intro⟩, step124256⟩, True.intro⟩, step124257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124258 : Forces 14 118 13 [1,6,0,10,0,9,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124259 : Forces 14 118 13 [1,6,12,10,0,9,11,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c4462902946),(834,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step156476 : Forces 14 118 14 [1,6,0,10,12,9,11,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156477 : Forces 14 118 14 [1,6,13,10,12,9,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step156478 : Forces 14 118 14 [1,6,0,10,12,9,11,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156479 : Forces 14 118 14 [1,6,0,10,12,9,11,4,0,8,13,3,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step124260 : Forces 14 118 13 [1,6,0,10,12,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156478⟩, True.intro⟩, step156479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124261 : Forces 14 118 13 [1,6,0,10,0,9,11,4,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124262 : Forces 14 118 13 [1,6,0,10,0,9,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76392 : Forces 14 118 12 [1,6,0,10,0,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124259⟩, True.intro⟩, step124260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124261⟩, True.intro⟩, step124262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76393 : Forces 14 118 12 [1,6,0,10,0,9,0,4,11,8,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76394 : Forces 14 118 12 [1,6,0,10,0,9,0,4,0,8,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39863 : Forces 14 118 11 [1,6,0,10,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76390⟩, True.intro⟩, step76391⟩, True.intro⟩, step76392⟩, True.intro⟩, step76393⟩, True.intro⟩, step76394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76395 : Forces 14 118 12 [1,6,0,0,10,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124263 : Forces 14 118 13 [1,6,11,0,10,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step156480 : Forces 14 118 14 [1,6,11,12,10,9,0,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156481 : Forces 14 118 14 [1,6,11,12,10,9,13,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156482 : Forces 14 118 14 [1,6,11,12,10,9,0,4,13,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156483 : Forces 14 118 14 [1,6,11,12,10,9,0,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124264 : Forces 14 118 13 [1,6,11,12,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156481⟩, True.intro⟩, step156482⟩, True.intro⟩, step156483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156484 : Forces 14 118 14 [1,6,11,0,10,9,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156485 : Forces 14 118 14 [1,6,11,13,10,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step156486 : Forces 14 118 14 [1,6,11,0,10,9,12,4,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step156487 : Forces 14 118 14 [1,6,11,0,10,9,12,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124265 : Forces 14 118 13 [1,6,11,0,10,9,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156486⟩, True.intro⟩, step156487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124266 : Forces 14 118 13 [1,6,11,0,10,9,0,4,12,8,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124267 : Forces 14 118 13 [1,6,11,0,10,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76396 : Forces 14 118 12 [1,6,11,0,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124264⟩, True.intro⟩, True.intro⟩, step124265⟩, True.intro⟩, step124266⟩, True.intro⟩, step124267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124268 : Forces 14 118 13 [1,6,0,11,10,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124269 : Forces 14 118 13 [1,6,12,11,10,9,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step124270 : Forces 14 118 13 [1,6,0,11,10,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124271 : Forces 14 118 13 [1,6,0,11,10,9,0,4,12,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step124272 : Forces 14 118 13 [1,6,0,11,10,9,0,4,0,8,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc24318818c2)] ?_
  decide +kernel

theorem step76397 : Forces 14 118 12 [1,6,0,11,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124270⟩, True.intro⟩, step124271⟩, True.intro⟩, step124272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124273 : Forces 14 118 13 [1,6,0,0,10,9,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step124274 : Forces 14 118 13 [1,6,12,0,10,9,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step124275 : Forces 14 118 13 [1,6,0,12,10,9,11,4,0,8,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124276 : Forces 14 118 13 [1,6,0,0,10,9,11,4,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124277 : Forces 14 118 13 [1,6,0,0,10,9,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76398 : Forces 14 118 12 [1,6,0,0,10,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124274⟩, step124275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124276⟩, True.intro⟩, step124277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76399 : Forces 14 118 12 [1,6,0,0,10,9,0,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step76400 : Forces 14 118 12 [1,6,0,0,10,9,0,4,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step39864 : Forces 14 118 11 [1,6,0,0,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76396⟩, step76397⟩, True.intro⟩, True.intro⟩, step76398⟩, True.intro⟩, step76399⟩, True.intro⟩, step76400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76401 : Forces 14 118 12 [1,6,0,0,0,9,10,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step76402 : Forces 14 118 12 [1,6,11,0,0,9,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025272258841842082102)] ?_
  decide +kernel

theorem step124278 : Forces 14 118 13 [1,6,0,11,0,9,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124279 : Forces 14 118 13 [1,6,12,11,0,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step124280 : Forces 14 118 13 [1,6,0,11,12,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step124281 : Forces 14 118 13 [1,6,0,11,0,9,10,4,12,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124282 : Forces 14 118 13 [1,6,0,11,0,9,10,4,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step76403 : Forces 14 118 12 [1,6,0,11,0,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124279⟩, True.intro⟩, step124280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124281⟩, True.intro⟩, step124282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124283 : Forces 14 118 13 [1,6,0,0,11,9,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step124284 : Forces 14 118 13 [1,6,12,0,11,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step124285 : Forces 14 118 13 [1,6,0,12,11,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step124286 : Forces 14 118 13 [1,6,0,0,11,9,10,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124287 : Forces 14 118 13 [1,6,0,0,11,9,10,4,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step76404 : Forces 14 118 12 [1,6,0,0,11,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124284⟩, step124285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124286⟩, True.intro⟩, step124287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76405 : Forces 14 118 12 [1,6,0,0,0,9,10,4,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step76406 : Forces 14 118 12 [1,6,0,0,0,9,10,4,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39865 : Forces 14 118 11 [1,6,0,0,0,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76402⟩, step76403⟩, step76404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76405⟩, True.intro⟩, step76406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39866 : Forces 14 118 11 [1,6,0,0,0,9,0,4,10,8,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step39867 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,8,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21346 : Forces 14 118 10 [1,6,0,0,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39862⟩, step39863⟩, step39864⟩, True.intro⟩, step39865⟩, True.intro⟩, step39866⟩, True.intro⟩, step39867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39868 : Forces 14 118 11 [1,6,0,0,0,0,9,4,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step39869 : Forces 14 118 11 [1,6,10,0,0,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step76407 : Forces 14 118 12 [1,6,0,10,0,0,9,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76408 : Forces 14 118 12 [1,6,11,10,0,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step124288 : Forces 14 118 13 [1,6,0,10,11,0,9,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124289 : Forces 14 118 13 [1,6,12,10,11,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step124290 : Forces 14 118 13 [1,6,0,10,11,12,9,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124291 : Forces 14 118 13 [1,6,0,10,11,0,9,4,12,8,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171698 : Forces 14 118 15 [1,6,0,10,11,0,9,4,0,8,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171699 : Forces 14 118 15 [1,6,14,10,11,0,9,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step171700 : Forces 14 118 15 [1,6,0,10,11,14,9,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 13 25 ?_
  decide +kernel

theorem step171701 : Forces 14 118 15 [1,6,0,10,11,0,9,4,14,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156488 : Forces 14 118 14 [1,6,0,10,11,0,9,4,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step171698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171699⟩, True.intro⟩, True.intro⟩, step171700⟩, True.intro⟩, True.intro⟩, step171701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124292 : Forces 14 118 13 [1,6,0,10,11,0,9,4,0,8,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156488
  decide +kernel

theorem step76409 : Forces 14 118 12 [1,6,0,10,11,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124289⟩, True.intro⟩, True.intro⟩, step124290⟩, True.intro⟩, True.intro⟩, step124291⟩, True.intro⟩, step124292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124293 : Forces 14 118 13 [1,6,0,10,0,11,9,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124294 : Forces 14 118 13 [1,6,12,10,0,11,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c4462902946),(834,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step171702 : Forces 14 118 15 [1,6,0,10,12,11,9,4,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171703 : Forces 14 118 15 [1,6,14,10,12,11,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171704 : Forces 14 118 15 [1,6,0,10,12,11,9,4,14,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step171705 : Forces 14 118 15 [1,6,0,10,12,11,9,4,0,8,14,3,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step156489 : Forces 14 118 14 [1,6,0,10,12,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171704⟩, True.intro⟩, step171705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124295 : Forces 14 118 13 [1,6,0,10,12,11,9,4,0,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156489
  decide +kernel

theorem step124296 : Forces 14 118 13 [1,6,0,10,0,11,9,4,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124297 : Forces 14 118 13 [1,6,0,10,0,11,9,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step76410 : Forces 14 118 12 [1,6,0,10,0,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124294⟩, True.intro⟩, step124295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124296⟩, True.intro⟩, step124297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76411 : Forces 14 118 12 [1,6,0,10,0,0,9,4,11,8,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76412 : Forces 14 118 12 [1,6,0,10,0,0,9,4,0,8,11,3,2] [] Required := by
  refine priced 10000 [(303,p 0xd9a940a49c9a241482c518828c2),(1061,p 0xa94940949c89e314824418820c2),(151,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step39870 : Forces 14 118 11 [1,6,0,10,0,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76408⟩, True.intro⟩, step76409⟩, step76410⟩, True.intro⟩, True.intro⟩, step76411⟩, True.intro⟩, step76412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76413 : Forces 14 118 12 [1,6,0,0,10,0,9,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124298 : Forces 14 118 13 [1,6,11,0,10,0,9,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124299 : Forces 14 118 13 [1,6,11,12,10,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step171706 : Forces 14 118 15 [1,6,11,0,10,12,9,4,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171707 : Forces 14 118 15 [1,6,11,14,10,12,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171708 : Forces 14 118 15 [1,6,11,0,10,12,9,4,14,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step171709 : Forces 14 118 15 [1,6,11,0,10,12,9,4,0,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156490 : Forces 14 118 14 [1,6,11,0,10,12,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171708⟩, True.intro⟩, step171709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124300 : Forces 14 118 13 [1,6,11,0,10,12,9,4,0,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156490
  decide +kernel

theorem step171710 : Forces 14 118 15 [1,6,11,0,10,0,9,4,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171711 : Forces 14 118 15 [1,6,11,14,10,0,9,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step171712 : Forces 14 118 15 [1,6,11,0,10,14,9,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step171713 : Forces 14 118 15 [1,6,11,0,10,0,9,4,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156491 : Forces 14 118 14 [1,6,11,0,10,0,9,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step171710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171711⟩, True.intro⟩, step171712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124301 : Forces 14 118 13 [1,6,11,0,10,0,9,4,12,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156491
  decide +kernel

theorem step124302 : Forces 14 118 13 [1,6,11,0,10,0,9,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76414 : Forces 14 118 12 [1,6,11,0,10,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124299⟩, True.intro⟩, step124300⟩, True.intro⟩, True.intro⟩, step124301⟩, True.intro⟩, step124302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124303 : Forces 14 118 13 [1,6,0,11,10,0,9,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124304 : Forces 14 118 13 [1,6,12,11,10,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step124305 : Forces 14 118 13 [1,6,0,11,10,12,9,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124306 : Forces 14 118 13 [1,6,0,11,10,0,9,4,12,8,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171714 : Forces 14 118 15 [1,6,0,11,10,0,9,4,0,8,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171715 : Forces 14 118 15 [1,6,14,11,10,0,9,4,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 13 25 ?_
  decide +kernel

theorem step171716 : Forces 14 118 15 [1,6,0,11,10,14,9,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step171717 : Forces 14 118 15 [1,6,0,11,10,0,9,4,14,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156492 : Forces 14 118 14 [1,6,0,11,10,0,9,4,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step171714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171715⟩, True.intro⟩, True.intro⟩, step171716⟩, True.intro⟩, True.intro⟩, step171717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124307 : Forces 14 118 13 [1,6,0,11,10,0,9,4,0,8,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156492
  decide +kernel

theorem step76415 : Forces 14 118 12 [1,6,0,11,10,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124304⟩, True.intro⟩, True.intro⟩, step124305⟩, True.intro⟩, True.intro⟩, step124306⟩, True.intro⟩, step124307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124308 : Forces 14 118 13 [1,6,0,0,10,11,9,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step171718 : Forces 14 118 15 [1,6,12,0,10,11,9,4,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171719 : Forces 14 118 15 [1,6,12,14,10,11,9,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step171720 : Forces 14 118 15 [1,6,12,0,10,11,9,4,14,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step171721 : Forces 14 118 15 [1,6,12,0,10,11,9,4,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step156493 : Forces 14 118 14 [1,6,12,0,10,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171720⟩, True.intro⟩, step171721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124309 : Forces 14 118 13 [1,6,12,0,10,11,9,4,0,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156493
  decide +kernel

theorem step124310 : Forces 14 118 13 [1,6,0,12,10,11,9,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0xd9ab51b352814938a4984a4a34518828c2),(476,p 0x366ad454a4a0524e2c418820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124311 : Forces 14 118 13 [1,6,0,0,10,11,9,4,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step124312 : Forces 14 118 13 [1,6,0,0,10,11,9,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step76416 : Forces 14 118 12 [1,6,0,0,10,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124309⟩, step124310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124311⟩, True.intro⟩, step124312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76417 : Forces 14 118 12 [1,6,0,0,10,0,9,4,11,8,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76418 : Forces 14 118 12 [1,6,0,0,10,0,9,4,0,8,11,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c88c628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step39871 : Forces 14 118 11 [1,6,0,0,10,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76414⟩, step76415⟩, True.intro⟩, step76416⟩, True.intro⟩, True.intro⟩, step76417⟩, True.intro⟩, step76418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39872 : Forces 14 118 11 [1,6,0,0,0,10,9,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step39873 : Forces 14 118 11 [1,6,0,0,0,0,9,4,10,8,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39874 : Forces 14 118 11 [1,6,0,0,0,0,9,4,0,8,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21347 : Forces 14 118 10 [1,6,0,0,0,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39869⟩, step39870⟩, step39871⟩, step39872⟩, True.intro⟩, True.intro⟩, step39873⟩, True.intro⟩, step39874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21348 : Forces 14 118 10 [1,6,0,0,0,0,0,4,9,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21349 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure14L118
