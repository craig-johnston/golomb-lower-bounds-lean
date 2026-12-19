import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28334 : Forces 14 118 11 [1,3,0,0,0,5,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step52347 : Forces 14 118 12 [1,3,10,0,0,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step52348 : Forces 14 118 12 [1,3,10,11,0,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step91458 : Forces 14 118 13 [1,3,10,0,11,5,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step91459 : Forces 14 118 13 [1,3,10,12,11,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step91460 : Forces 14 118 13 [1,3,10,0,11,5,12,9,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174228 : Forces 14 118 16 [1,3,10,0,11,5,0,9,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174229 : Forces 14 118 16 [1,3,10,15,11,5,0,9,12,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step185046 : Forces 14 118 18 [1,3,10,0,11,5,15,9,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185047 : Forces 14 118 18 [1,3,10,17,11,5,15,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step185048 : Forces 14 118 18 [1,3,10,0,11,5,15,9,12,7,17,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step181073 : Forces 14 118 17 [1,3,10,0,11,5,15,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step185046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174230 : Forces 14 118 16 [1,3,10,0,11,5,15,9,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181073
  decide +kernel

theorem step174231 : Forces 14 118 16 [1,3,10,0,11,5,0,9,12,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161939 : Forces 14 118 15 [1,3,10,0,11,5,0,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174229⟩, True.intro⟩, True.intro⟩, step174230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135285 : Forces 14 118 14 [1,3,10,0,11,5,0,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161939
  decide +kernel

theorem step91461 : Forces 14 118 13 [1,3,10,0,11,5,0,9,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135285
  decide +kernel

theorem step91462 : Forces 14 118 13 [1,3,10,0,11,5,0,9,0,7,12,6,2] [] Required := by
  refine priced 5000 [(769,p 0x5ca4a0890730739468841842082102),(385,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step52349 : Forces 14 118 12 [1,3,10,0,11,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91459⟩, True.intro⟩, True.intro⟩, step91460⟩, True.intro⟩, step91461⟩, True.intro⟩, step91462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91463 : Forces 14 118 13 [1,3,10,0,0,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step91464 : Forces 14 118 13 [1,3,10,12,0,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step91465 : Forces 14 118 13 [1,3,10,0,12,5,11,9,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174232 : Forces 14 118 16 [1,3,10,0,0,5,11,9,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step174233 : Forces 14 118 16 [1,3,10,15,0,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step174234 : Forces 14 118 16 [1,3,10,0,15,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step174235 : Forces 14 118 16 [1,3,10,0,0,5,11,9,12,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161940 : Forces 14 118 15 [1,3,10,0,0,5,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174233⟩, step174234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135286 : Forces 14 118 14 [1,3,10,0,0,5,11,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161940
  decide +kernel

theorem step91466 : Forces 14 118 13 [1,3,10,0,0,5,11,9,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135286
  decide +kernel

theorem step91467 : Forces 14 118 13 [1,3,10,0,0,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52350 : Forces 14 118 12 [1,3,10,0,0,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91464⟩, step91465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91466⟩, True.intro⟩, step91467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91468 : Forces 14 118 13 [1,3,10,0,0,5,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174236 : Forces 14 118 16 [1,3,10,12,0,5,0,9,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step174237 : Forces 14 118 16 [1,3,10,12,15,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step174238 : Forces 14 118 16 [1,3,10,12,0,5,15,9,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174239 : Forces 14 118 16 [1,3,10,12,0,5,0,9,11,7,15,6,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step161941 : Forces 14 118 15 [1,3,10,12,0,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174237⟩, True.intro⟩, step174238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135287 : Forces 14 118 14 [1,3,10,12,0,5,0,9,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161941
  decide +kernel

theorem step91469 : Forces 14 118 13 [1,3,10,12,0,5,0,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135287
  decide +kernel

theorem step174240 : Forces 14 118 16 [1,3,10,0,12,5,0,9,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174241 : Forces 14 118 16 [1,3,10,15,12,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step174242 : Forces 14 118 16 [1,3,10,0,12,5,15,9,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174243 : Forces 14 118 16 [1,3,10,0,12,5,0,9,11,7,15,6,2] [] Required := by
  refine priced 10004 [(667,p 0xa94730839478c41862083102),(1333,p 0x3c73982108)] ?_
  decide +kernel

theorem step161942 : Forces 14 118 15 [1,3,10,0,12,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174241⟩, True.intro⟩, True.intro⟩, step174242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135288 : Forces 14 118 14 [1,3,10,0,12,5,0,9,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161942
  decide +kernel

theorem step91470 : Forces 14 118 13 [1,3,10,0,12,5,0,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135288
  decide +kernel

theorem step174244 : Forces 14 118 16 [1,3,10,0,0,5,12,9,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step181074 : Forces 14 118 17 [1,3,10,15,0,5,12,9,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step181075 : Forces 14 118 17 [1,3,10,15,16,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step181076 : Forces 14 118 17 [1,3,10,15,0,5,12,9,11,7,16,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step174245 : Forces 14 118 16 [1,3,10,15,0,5,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174246 : Forces 14 118 16 [1,3,10,0,15,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174247 : Forces 14 118 16 [1,3,10,0,0,5,12,9,11,7,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161943 : Forces 14 118 15 [1,3,10,0,0,5,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174245⟩, step174246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135289 : Forces 14 118 14 [1,3,10,0,0,5,12,9,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161943
  decide +kernel

theorem step91471 : Forces 14 118 13 [1,3,10,0,0,5,12,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135289
  decide +kernel

theorem step91472 : Forces 14 118 13 [1,3,10,0,0,5,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52351 : Forces 14 118 12 [1,3,10,0,0,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91469⟩, step91470⟩, True.intro⟩, step91471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52352 : Forces 14 118 12 [1,3,10,0,0,5,0,9,0,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step28335 : Forces 14 118 11 [1,3,10,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52348⟩, step52349⟩, True.intro⟩, step52350⟩, True.intro⟩, step52351⟩, True.intro⟩, step52352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52353 : Forces 14 118 12 [1,3,0,10,0,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52354 : Forces 14 118 12 [1,3,11,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cb4a0a9473111ca40c51862883142),(741,p 0x6cd5a8a94941320e61e3148),(370,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step91473 : Forces 14 118 13 [1,3,0,10,11,5,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91474 : Forces 14 118 13 [1,3,12,10,11,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91475 : Forces 14 118 13 [1,3,0,10,11,5,12,9,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91476 : Forces 14 118 13 [1,3,0,10,11,5,0,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91477 : Forces 14 118 13 [1,3,0,10,11,5,0,9,0,7,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd4a0a94730839441c834618830c2),(833,p 0x2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step52355 : Forces 14 118 12 [1,3,0,10,11,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91475⟩, True.intro⟩, step91476⟩, True.intro⟩, step91477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91478 : Forces 14 118 13 [1,3,0,10,0,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91479 : Forces 14 118 13 [1,3,12,10,0,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step135290 : Forces 14 118 14 [1,3,0,10,12,5,11,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step135291 : Forces 14 118 14 [1,3,13,10,12,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step135292 : Forces 14 118 14 [1,3,0,10,12,5,11,9,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step135293 : Forces 14 118 14 [1,3,0,10,12,5,11,9,0,7,13,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step91480 : Forces 14 118 13 [1,3,0,10,12,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135292⟩, True.intro⟩, step135293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135294 : Forces 14 118 14 [1,3,0,10,0,5,11,9,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135295 : Forces 14 118 14 [1,3,13,10,0,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step135296 : Forces 14 118 14 [1,3,0,10,13,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step135297 : Forces 14 118 14 [1,3,0,10,0,5,11,9,12,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step91481 : Forces 14 118 13 [1,3,0,10,0,5,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135295⟩, True.intro⟩, step135296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91482 : Forces 14 118 13 [1,3,0,10,0,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52356 : Forces 14 118 12 [1,3,0,10,0,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91479⟩, True.intro⟩, step91480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91481⟩, True.intro⟩, step91482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91483 : Forces 14 118 13 [1,3,0,10,0,5,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step135298 : Forces 14 118 14 [1,3,12,10,0,5,0,9,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step135299 : Forces 14 118 14 [1,3,12,10,13,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135300 : Forces 14 118 14 [1,3,12,10,0,5,13,9,11,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step135301 : Forces 14 118 14 [1,3,12,10,0,5,0,9,11,7,13,6,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step91484 : Forces 14 118 13 [1,3,12,10,0,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135299⟩, True.intro⟩, step135300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91485 : Forces 14 118 13 [1,3,0,10,12,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step135302 : Forces 14 118 14 [1,3,0,10,0,5,12,9,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135303 : Forces 14 118 14 [1,3,13,10,0,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step135304 : Forces 14 118 14 [1,3,0,10,13,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135305 : Forces 14 118 14 [1,3,0,10,0,5,12,9,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91486 : Forces 14 118 13 [1,3,0,10,0,5,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135303⟩, True.intro⟩, step135304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91487 : Forces 14 118 13 [1,3,0,10,0,5,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52357 : Forces 14 118 12 [1,3,0,10,0,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91484⟩, True.intro⟩, step91485⟩, True.intro⟩, step91486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52358 : Forces 14 118 12 [1,3,0,10,0,5,0,9,0,7,11,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xb94941120e61e314824418820c2),(667,p 0xb94941120e61e31481c318818c2)] ?_
  decide +kernel

theorem step28336 : Forces 14 118 11 [1,3,0,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52354⟩, True.intro⟩, step52355⟩, True.intro⟩, step52356⟩, True.intro⟩, step52357⟩, True.intro⟩, step52358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52359 : Forces 14 118 12 [1,3,0,0,10,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52360 : Forces 14 118 12 [1,3,11,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step91488 : Forces 14 118 13 [1,3,0,11,10,5,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91489 : Forces 14 118 13 [1,3,12,11,10,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91490 : Forces 14 118 13 [1,3,0,11,10,5,12,9,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91491 : Forces 14 118 13 [1,3,0,11,10,5,0,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91492 : Forces 14 118 13 [1,3,0,11,10,5,0,9,0,7,12,6,2] [] Required := by
  refine priced 10000 [(263,p 0x6cd4a0a94730939441c834618830c2),(790,p 0x2e525044839839ca24418820c2),(526,p 0x2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step52361 : Forces 14 118 12 [1,3,0,11,10,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91490⟩, True.intro⟩, step91491⟩, True.intro⟩, step91492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91493 : Forces 14 118 13 [1,3,0,0,10,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91494 : Forces 14 118 13 [1,3,12,0,10,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step135306 : Forces 14 118 14 [1,3,0,12,10,5,11,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step135307 : Forces 14 118 14 [1,3,13,12,10,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step135308 : Forces 14 118 14 [1,3,0,12,10,5,11,9,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step135309 : Forces 14 118 14 [1,3,0,12,10,5,11,9,0,7,13,6,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step91495 : Forces 14 118 13 [1,3,0,12,10,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135308⟩, True.intro⟩, step135309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91496 : Forces 14 118 13 [1,3,0,0,10,5,11,9,12,7,0,6,2] [] Required := by
  refine priced 5002 [(349,p 0x6cd5a86ad2356816b39134618830c2),(116,p 0xd96b5091c318818c2)] ?_
  decide +kernel

theorem step91497 : Forces 14 118 13 [1,3,0,0,10,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52362 : Forces 14 118 12 [1,3,0,0,10,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91494⟩, step91495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91496⟩, True.intro⟩, step91497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52363 : Forces 14 118 12 [1,3,0,0,10,5,0,9,11,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step52364 : Forces 14 118 12 [1,3,0,0,10,5,0,9,0,7,11,6,2] [] Required := by
  refine priced 9999 [(192,p 0xd9a941528e612728f34618830c2),(962,p 0xb94941120e60e728d24418820c2),(192,p 0xa94941120e60e728d24318818c2),(192,p 0xa94941120e60e728d1c318818c2),(193,p 0xa94941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step28337 : Forces 14 118 11 [1,3,0,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52360⟩, step52361⟩, True.intro⟩, True.intro⟩, step52362⟩, True.intro⟩, step52363⟩, True.intro⟩, step52364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52365 : Forces 14 118 12 [1,3,0,0,0,5,10,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step52366 : Forces 14 118 12 [1,3,11,0,0,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step91498 : Forces 14 118 13 [1,3,0,11,0,5,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91499 : Forces 14 118 13 [1,3,12,11,0,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step135310 : Forces 14 118 14 [1,3,0,11,12,5,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step135311 : Forces 14 118 14 [1,3,13,11,12,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step135312 : Forces 14 118 14 [1,3,0,11,12,5,10,9,13,7,0,6,2] [] Required := by
  refine priced 9997 [(185,p 0xd9ab50d5a45ad034618830c2),(371,p 0x6cd5a85ad224418820c2),(925,p 0x366ad424418820c2)] ?_
  decide +kernel

theorem step135313 : Forces 14 118 14 [1,3,0,11,12,5,10,9,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step91500 : Forces 14 118 13 [1,3,0,11,12,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135312⟩, True.intro⟩, step135313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91501 : Forces 14 118 13 [1,3,0,11,0,5,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91502 : Forces 14 118 13 [1,3,0,11,0,5,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step52367 : Forces 14 118 12 [1,3,0,11,0,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91499⟩, True.intro⟩, step91500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91501⟩, True.intro⟩, step91502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91503 : Forces 14 118 13 [1,3,0,0,11,5,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91504 : Forces 14 118 13 [1,3,12,0,11,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step135314 : Forces 14 118 14 [1,3,0,12,11,5,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step135315 : Forces 14 118 14 [1,3,13,12,11,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step135316 : Forces 14 118 14 [1,3,0,12,11,5,10,9,13,7,0,6,2] [] Required := by
  refine priced 9997 [(185,p 0xd9ab50d5a45ad034618830c2),(371,p 0x6cd5a85ad224418820c2),(925,p 0x366ad424418820c2)] ?_
  decide +kernel

theorem step135317 : Forces 14 118 14 [1,3,0,12,11,5,10,9,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step91505 : Forces 14 118 13 [1,3,0,12,11,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135316⟩, True.intro⟩, step135317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91506 : Forces 14 118 13 [1,3,0,0,11,5,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91507 : Forces 14 118 13 [1,3,0,0,11,5,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step52368 : Forces 14 118 12 [1,3,0,0,11,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91504⟩, step91505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91506⟩, True.intro⟩, step91507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91508 : Forces 14 118 13 [1,3,0,0,0,5,10,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step91509 : Forces 14 118 13 [1,3,12,0,0,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91510 : Forces 14 118 13 [1,3,0,12,0,5,10,9,11,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91511 : Forces 14 118 13 [1,3,0,0,12,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step91512 : Forces 14 118 13 [1,3,0,0,0,5,10,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52369 : Forces 14 118 12 [1,3,0,0,0,5,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91509⟩, step91510⟩, step91511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52370 : Forces 14 118 12 [1,3,0,0,0,5,10,9,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28338 : Forces 14 118 11 [1,3,0,0,0,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52366⟩, step52367⟩, step52368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52369⟩, True.intro⟩, step52370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52371 : Forces 14 118 12 [1,3,0,0,0,5,0,9,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91513 : Forces 14 118 13 [1,3,11,0,0,5,0,9,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91514 : Forces 14 118 13 [1,3,11,12,0,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91515 : Forces 14 118 13 [1,3,11,0,12,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91516 : Forces 14 118 13 [1,3,11,0,0,5,12,9,10,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91517 : Forces 14 118 13 [1,3,11,0,0,5,0,9,10,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52372 : Forces 14 118 12 [1,3,11,0,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91514⟩, step91515⟩, True.intro⟩, step91516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91518 : Forces 14 118 13 [1,3,0,11,0,5,0,9,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91519 : Forces 14 118 13 [1,3,12,11,0,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91520 : Forces 14 118 13 [1,3,0,11,12,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91521 : Forces 14 118 13 [1,3,0,11,0,5,12,9,10,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91522 : Forces 14 118 13 [1,3,0,11,0,5,0,9,10,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52373 : Forces 14 118 12 [1,3,0,11,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91519⟩, True.intro⟩, step91520⟩, True.intro⟩, step91521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52374 : Forces 14 118 12 [1,3,0,0,11,5,0,9,10,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step91523 : Forces 14 118 13 [1,3,0,0,0,5,11,9,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step91524 : Forces 14 118 13 [1,3,12,0,0,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91525 : Forces 14 118 13 [1,3,0,12,0,5,11,9,10,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91526 : Forces 14 118 13 [1,3,0,0,12,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91527 : Forces 14 118 13 [1,3,0,0,0,5,11,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52375 : Forces 14 118 12 [1,3,0,0,0,5,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91524⟩, step91525⟩, step91526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52376 : Forces 14 118 12 [1,3,0,0,0,5,0,9,10,7,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28339 : Forces 14 118 11 [1,3,0,0,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step52371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52372⟩, step52373⟩, step52374⟩, True.intro⟩, step52375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28340 : Forces 14 118 11 [1,3,0,0,0,5,0,9,0,7,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14957 : Forces 14 118 10 [1,3,0,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28335⟩, step28336⟩, step28337⟩, True.intro⟩, step28338⟩, True.intro⟩, step28339⟩, True.intro⟩, step28340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28341 : Forces 14 118 11 [1,3,0,0,0,5,0,0,9,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step52377 : Forces 14 118 12 [1,3,10,0,0,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step52378 : Forces 14 118 12 [1,3,10,11,0,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 10004 [(488,p 0x366ad435692ea9473111ca40c51862883142),(732,p 0x6cd5a85ad255320e61e3148),(243,p 0x2239ce)] ?_
  decide +kernel

theorem step52379 : Forces 14 118 12 [1,3,10,0,11,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52380 : Forces 14 118 12 [1,3,10,0,0,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91528 : Forces 14 118 13 [1,3,10,0,0,5,0,11,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91529 : Forces 14 118 13 [1,3,10,12,0,5,0,11,9,7,0,6,2] [] Required := by
  refine priced 10000 [(638,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(426,p 0x1b356a16b49320e61a3148),(851,p 0x39ce)] ?_
  decide +kernel

theorem step91530 : Forces 14 118 13 [1,3,10,0,12,5,0,11,9,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91531 : Forces 14 118 13 [1,3,10,0,0,5,12,11,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step91532 : Forces 14 118 13 [1,3,10,0,0,5,0,11,9,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52381 : Forces 14 118 12 [1,3,10,0,0,5,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91529⟩, step91530⟩, True.intro⟩, step91531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52382 : Forces 14 118 12 [1,3,10,0,0,5,0,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step28342 : Forces 14 118 11 [1,3,10,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step52377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52378⟩, step52379⟩, True.intro⟩, step52380⟩, step52381⟩, True.intro⟩, True.intro⟩, step52382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52383 : Forces 14 118 12 [1,3,0,10,0,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step52384 : Forces 14 118 12 [1,3,11,10,0,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 10004 [(488,p 0x366ad435692ea9473111ca40c51862883142),(732,p 0x6cd5a85ad255320e61e3148),(243,p 0x2239ce)] ?_
  decide +kernel

theorem step52385 : Forces 14 118 12 [1,3,0,10,11,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52386 : Forces 14 118 12 [1,3,0,10,0,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91533 : Forces 14 118 13 [1,3,0,10,0,5,0,11,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91534 : Forces 14 118 13 [1,3,12,10,0,5,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91535 : Forces 14 118 13 [1,3,0,10,12,5,0,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step135318 : Forces 14 118 14 [1,3,0,10,0,5,12,11,9,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135319 : Forces 14 118 14 [1,3,13,10,0,5,12,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step135320 : Forces 14 118 14 [1,3,0,10,13,5,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step135321 : Forces 14 118 14 [1,3,0,10,0,5,12,11,9,7,13,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step91536 : Forces 14 118 13 [1,3,0,10,0,5,12,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step135318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135319⟩, True.intro⟩, step135320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91537 : Forces 14 118 13 [1,3,0,10,0,5,0,11,9,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52387 : Forces 14 118 12 [1,3,0,10,0,5,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91534⟩, True.intro⟩, step91535⟩, True.intro⟩, step91536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52388 : Forces 14 118 12 [1,3,0,10,0,5,0,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step28343 : Forces 14 118 11 [1,3,0,10,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step52383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52384⟩, True.intro⟩, step52385⟩, True.intro⟩, step52386⟩, step52387⟩, True.intro⟩, True.intro⟩, step52388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52389 : Forces 14 118 12 [1,3,0,0,10,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step52390 : Forces 14 118 12 [1,3,11,0,10,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step52391 : Forces 14 118 12 [1,3,0,11,10,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step52392 : Forces 14 118 12 [1,3,0,0,10,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52393 : Forces 14 118 12 [1,3,0,0,10,5,0,11,9,7,0,6,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step52394 : Forces 14 118 12 [1,3,0,0,10,5,0,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step28344 : Forces 14 118 11 [1,3,0,0,10,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step52389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52390⟩, step52391⟩, True.intro⟩, True.intro⟩, step52392⟩, step52393⟩, True.intro⟩, True.intro⟩, step52394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52395 : Forces 14 118 12 [1,3,0,0,0,5,10,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52396 : Forces 14 118 12 [1,3,11,0,0,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step91538 : Forces 14 118 13 [1,3,0,11,0,5,10,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91539 : Forces 14 118 13 [1,3,12,11,0,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91540 : Forces 14 118 13 [1,3,0,11,12,5,10,0,9,7,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0xd9ab50d5a4b94838a418420a34618830c2),(384,p 0xd9ab50d5a4b94838a418420a34518828c2),(257,p 0x6cd5a86ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step91541 : Forces 14 118 13 [1,3,0,11,0,5,10,12,9,7,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91542 : Forces 14 118 13 [1,3,0,11,0,5,10,0,9,7,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52397 : Forces 14 118 12 [1,3,0,11,0,5,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91539⟩, True.intro⟩, step91540⟩, True.intro⟩, True.intro⟩, step91541⟩, True.intro⟩, True.intro⟩, step91542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52398 : Forces 14 118 12 [1,3,0,0,11,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step91543 : Forces 14 118 13 [1,3,0,0,0,5,10,11,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step91544 : Forces 14 118 13 [1,3,12,0,0,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91545 : Forces 14 118 13 [1,3,0,12,0,5,10,11,9,7,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91546 : Forces 14 118 13 [1,3,0,0,12,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step91547 : Forces 14 118 13 [1,3,0,0,0,5,10,11,9,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52399 : Forces 14 118 12 [1,3,0,0,0,5,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91544⟩, step91545⟩, step91546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52400 : Forces 14 118 12 [1,3,0,0,0,5,10,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step28345 : Forces 14 118 11 [1,3,0,0,0,5,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step52395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52396⟩, step52397⟩, step52398⟩, True.intro⟩, True.intro⟩, step52399⟩, True.intro⟩, True.intro⟩, step52400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52401 : Forces 14 118 12 [1,3,0,0,0,5,0,10,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91548 : Forces 14 118 13 [1,3,11,0,0,5,0,10,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91549 : Forces 14 118 13 [1,3,11,12,0,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91550 : Forces 14 118 13 [1,3,11,0,12,5,0,10,9,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step135322 : Forces 14 118 14 [1,3,11,0,0,5,12,10,9,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step135323 : Forces 14 118 14 [1,3,11,13,0,5,12,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step135324 : Forces 14 118 14 [1,3,11,0,13,5,12,10,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step135325 : Forces 14 118 14 [1,3,11,0,0,5,12,10,9,7,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step91551 : Forces 14 118 13 [1,3,11,0,0,5,12,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step135322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135323⟩, step135324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91552 : Forces 14 118 13 [1,3,11,0,0,5,0,10,9,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52402 : Forces 14 118 12 [1,3,11,0,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91549⟩, step91550⟩, True.intro⟩, step91551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91553 : Forces 14 118 13 [1,3,0,11,0,5,0,10,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91554 : Forces 14 118 13 [1,3,12,11,0,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91555 : Forces 14 118 13 [1,3,0,11,12,5,0,10,9,7,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step91556 : Forces 14 118 13 [1,3,0,11,0,5,12,10,9,7,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91557 : Forces 14 118 13 [1,3,0,11,0,5,0,10,9,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52403 : Forces 14 118 12 [1,3,0,11,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step91553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91554⟩, True.intro⟩, step91555⟩, True.intro⟩, step91556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52404 : Forces 14 118 12 [1,3,0,0,11,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52405 : Forces 14 118 12 [1,3,0,0,0,5,11,10,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52406 : Forces 14 118 12 [1,3,0,0,0,5,0,10,9,7,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28346 : Forces 14 118 11 [1,3,0,0,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step52401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52402⟩, step52403⟩, step52404⟩, True.intro⟩, step52405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28347 : Forces 14 118 11 [1,3,0,0,0,5,0,0,9,7,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step14958 : Forces 14 118 10 [1,3,0,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step28341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28342⟩, step28343⟩, step28344⟩, True.intro⟩, step28345⟩, step28346⟩, True.intro⟩, True.intro⟩, step28347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14959 : Forces 14 118 10 [1,3,0,0,0,5,0,0,0,7,9,6,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step14960 : Forces 14 118 10 [1,3,0,0,0,5,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14961 : Forces 14 118 10 [1,3,9,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
