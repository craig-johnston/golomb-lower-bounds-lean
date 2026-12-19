import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22134 : Forces 14 118 10 [3,1,0,0,0,5,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22135 : Forces 14 118 10 [3,1,9,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step41351 : Forces 14 118 11 [3,1,0,9,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step41352 : Forces 14 118 11 [3,1,10,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(114,p 0x6db6cd4a0a9473131ca40c51862883142),(113,p 0x6db6cb4a0a9473131ca40c51862883142),(228,p 0x6db6cb4a0a9273111ca40c51862883142),(454,p 0xdb6b94941324e61e3148),(227,p 0xdb6a92941120e61e3148),(228,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step41353 : Forces 14 118 11 [3,1,0,9,10,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step41354 : Forces 14 118 11 [3,1,0,9,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10004 [(286,p 0x6db6cb4a0524e252622414834618828c2),(571,p 0x6db5ca4a04a4e25261e394824418820c2),(286,p 0x36daa525025271e314824418820c2),(286,p 0x36caa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step41355 : Forces 14 118 11 [3,1,0,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa41528e626414834618830c2),(416,p 0x6db2d4914a41324e61e314824418820c2),(417,p 0x36b94a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step41356 : Forces 14 118 11 [3,1,0,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79488 : Forces 14 118 12 [3,1,0,9,0,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79489 : Forces 14 118 12 [3,1,11,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x32a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step79490 : Forces 14 118 12 [3,1,0,9,11,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step79491 : Forces 14 118 12 [3,1,0,9,0,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step79492 : Forces 14 118 12 [3,1,0,9,0,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step79493 : Forces 14 118 12 [3,1,0,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9a941524e622414834618830c2),(833,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step41357 : Forces 14 118 11 [3,1,0,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79489⟩, True.intro⟩, step79490⟩, True.intro⟩, step79491⟩, True.intro⟩, step79492⟩, step79493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22136 : Forces 14 118 10 [3,1,0,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41352⟩, True.intro⟩, step41353⟩, True.intro⟩, step41354⟩, True.intro⟩, step41355⟩, step41356⟩, step41357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41358 : Forces 14 118 11 [3,1,0,0,9,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step41359 : Forces 14 118 11 [3,1,10,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step41360 : Forces 14 118 11 [3,1,0,10,9,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step41361 : Forces 14 118 11 [3,1,0,0,9,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x6db6cb4a0524e292612929134618830c2),(435,p 0x1b6d5292812938d24418818c2),(434,p 0xdaea92940b1c318818c2),(435,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step41362 : Forces 14 118 11 [3,1,0,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step79494 : Forces 14 118 12 [3,1,0,0,9,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79495 : Forces 14 118 12 [3,1,11,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10005 [(323,p 0x366ad46cd4a0a94730939488c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082102),(322,p 0x316b12948739c2108),(968,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step79496 : Forces 14 118 12 [3,1,0,11,9,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step79497 : Forces 14 118 12 [3,1,0,0,9,5,11,7,0,10,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46cc4a0524e292612929134618830c2),(1,p 0xd9ab515292812938d2c518820c2),(1,p 0xd9ab515292812938d24418820c2),(4,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step79498 : Forces 14 118 12 [3,1,0,0,9,5,0,7,11,10,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79499 : Forces 14 118 12 [3,1,0,0,9,5,0,7,0,10,11,6,2] [] Required := by
  refine priced 10004 [(323,p 0xd9a941528e612729134618830c2),(322,p 0xb94941120e60e728d24418820c2),(645,p 0xa94941120e60e728d24418818c2),(323,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step41363 : Forces 14 118 11 [3,1,0,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step79494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79495⟩, step79496⟩, True.intro⟩, True.intro⟩, step79497⟩, True.intro⟩, step79498⟩, True.intro⟩, step79499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79500 : Forces 14 118 12 [3,1,0,0,9,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79501 : Forces 14 118 12 [3,1,11,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1b5ca4a0890730739468a41852082102),(2143,p 0xaa64a504473982108),(2143,p 0x5494a42108)] ?_
  decide +kernel

theorem step79502 : Forces 14 118 12 [3,1,0,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6cd4a0a94730939441c834618830c2),(345,p 0x1b6cb4a0992730839439c834618830c2),(344,p 0xdaa4a504c839841ca24418818c2)] ?_
  decide +kernel

theorem step79503 : Forces 14 118 12 [3,1,0,0,9,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step79504 : Forces 14 118 12 [3,1,0,0,9,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step79505 : Forces 14 118 12 [3,1,0,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine priced 10004 [(323,p 0xd9a941528e612729134618830c2),(322,p 0xb94941120e60e728d24418820c2),(645,p 0xa94941120e60e728d24418818c2),(323,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step41364 : Forces 14 118 11 [3,1,0,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79501⟩, step79502⟩, True.intro⟩, True.intro⟩, step79503⟩, True.intro⟩, step79504⟩, step79505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22137 : Forces 14 118 10 [3,1,0,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41359⟩, step41360⟩, True.intro⟩, True.intro⟩, step41361⟩, True.intro⟩, step41362⟩, step41363⟩, step41364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22138 : Forces 14 118 10 [3,1,0,0,0,5,9,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9a940a49c524c4d12c418820c2),(457,p 0xdb6a94940a49c4a4c44f2c418820c2),(457,p 0xdb6a94940949c4a4c44d24418820c2),(411,p 0x6db54a4a04a4e3cd24418820c2),(319,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step41365 : Forces 14 118 11 [3,1,0,0,0,5,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41366 : Forces 14 118 11 [3,1,10,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step41367 : Forces 14 118 11 [3,1,0,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x6db35491aa41528e626414834618830c2),(151,p 0x6db2d4914a41324e61e314824418820c2),(379,p 0x6d9294914a41320e61a314824418820c2),(227,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step41368 : Forces 14 118 11 [3,1,0,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step41369 : Forces 14 118 11 [3,1,0,0,0,5,10,7,9,0,0,6,2] [] Required := by
  refine priced 9999 [(212,p 0x6db35491aa40b51c528c5533c718838c2),(85,p 0x6db354916a40a51c528c4cf24418820c2),(871,p 0x1b6ca52452903cd24418820c2),(361,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step41370 : Forces 14 118 11 [3,1,0,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step41371 : Forces 14 118 11 [3,1,0,0,0,5,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step22139 : Forces 14 118 10 [3,1,0,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step41365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41366⟩, step41367⟩, step41368⟩, True.intro⟩, step41369⟩, True.intro⟩, True.intro⟩, step41370⟩, step41371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41372 : Forces 14 118 11 [3,1,0,0,0,5,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step127722 : Forces 14 118 13 [3,1,10,0,0,5,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step127723 : Forces 14 118 13 [3,1,10,12,0,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step158188 : Forces 14 118 14 [3,1,10,0,12,5,0,7,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158189 : Forces 14 118 14 [3,1,10,13,12,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158190 : Forces 14 118 14 [3,1,10,0,12,5,13,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step158191 : Forces 14 118 14 [3,1,10,0,12,5,0,7,13,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step158192 : Forces 14 118 14 [3,1,10,0,12,5,0,7,0,9,13,6,2] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step127724 : Forces 14 118 13 [3,1,10,0,12,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158189⟩, True.intro⟩, True.intro⟩, step158190⟩, True.intro⟩, step158191⟩, True.intro⟩, step158192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127725 : Forces 14 118 13 [3,1,10,0,0,5,12,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step127726 : Forces 14 118 13 [3,1,10,0,0,5,0,7,12,9,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step127727 : Forces 14 118 13 [3,1,10,0,0,5,0,7,0,9,12,6,2] [] Required := by
  refine priced 11 [(2,p 0xa94941120e61a58841842082102),(1,p 0x99294111ce61a2108),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step79506 : Forces 14 118 12 [3,1,10,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step127722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127723⟩, step127724⟩, True.intro⟩, step127725⟩, True.intro⟩, step127726⟩, True.intro⟩, step127727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41373 : Forces 14 118 11 [3,1,10,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step79506
  decide +kernel

theorem step41374 : Forces 14 118 11 [3,1,0,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79507 : Forces 14 118 12 [3,1,0,0,10,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79508 : Forces 14 118 12 [3,1,11,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step79509 : Forces 14 118 12 [3,1,0,11,10,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step79510 : Forces 14 118 12 [3,1,0,0,10,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46cc4a0524e292612929134618830c2),(1,p 0xd9ab515292812938d2c518820c2),(1,p 0xd9ab515292812938d24418820c2),(4,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step79511 : Forces 14 118 12 [3,1,0,0,10,5,0,7,11,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79512 : Forces 14 118 12 [3,1,0,0,10,5,0,7,0,9,11,6,2] [] Required := by
  refine priced 10004 [(323,p 0xd9a941528e612729134618830c2),(322,p 0xb94941120e60e728d24418820c2),(645,p 0xa94941120e60e728d24418818c2),(323,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step41375 : Forces 14 118 11 [3,1,0,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step79507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79508⟩, step79509⟩, True.intro⟩, True.intro⟩, step79510⟩, True.intro⟩, step79511⟩, True.intro⟩, step79512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41376 : Forces 14 118 11 [3,1,0,0,0,5,10,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step41377 : Forces 14 118 11 [3,1,0,0,0,5,0,7,10,9,0,6,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step41378 : Forces 14 118 11 [3,1,0,0,0,5,0,7,0,9,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22140 : Forces 14 118 10 [3,1,0,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step41372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41373⟩, step41374⟩, step41375⟩, True.intro⟩, step41376⟩, True.intro⟩, step41377⟩, True.intro⟩, step41378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41379 : Forces 14 118 11 [3,1,0,0,0,5,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41380 : Forces 14 118 11 [3,1,10,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 10003 [(385,p 0x36d9a941324e62268c41862083102),(769,p 0x36a94941320e61e68841842082102),(769,p 0x2a99294111ce61a2108)] ?_
  decide +kernel

theorem step79513 : Forces 14 118 12 [3,1,0,10,0,5,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79514 : Forces 14 118 12 [3,1,11,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79515 : Forces 14 118 12 [3,1,0,10,11,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 5001 [(181,p 0x1b6cd4a0a94730939441c834618830c2),(109,p 0x1b6cb4a0992730839439c834618830c2),(181,p 0xdaa52504c839839ca24418820c2),(145,p 0x5d325282241cc1c318818c2)] ?_
  decide +kernel

theorem step79516 : Forces 14 118 12 [3,1,0,10,0,5,11,7,0,0,9,6,2] [] Required := by
  refine priced 10002 [(952,p 0x1b5ca4a04a4e252622394824418820c2),(477,p 0xdaa525025271e314824418820c2),(476,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127728 : Forces 14 118 13 [3,1,0,10,0,5,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127729 : Forces 14 118 13 [3,1,12,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine priced 10001 [(714,p 0x36529229482641cc3c62902946),(715,p 0xd94a49120e61a3148),(714,p 0x18a51120e61a3148)] ?_
  decide +kernel

theorem step127730 : Forces 14 118 13 [3,1,0,10,12,5,0,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step127731 : Forces 14 118 13 [3,1,0,10,0,5,12,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step127732 : Forces 14 118 13 [3,1,0,10,0,5,0,7,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79517 : Forces 14 118 12 [3,1,0,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step127728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127729⟩, True.intro⟩, step127730⟩, True.intro⟩, step127731⟩, True.intro⟩, True.intro⟩, step127732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79518 : Forces 14 118 12 [3,1,0,10,0,5,0,7,0,11,9,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41381 : Forces 14 118 11 [3,1,0,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step79513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79514⟩, True.intro⟩, step79515⟩, True.intro⟩, step79516⟩, True.intro⟩, step79517⟩, step79518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41382 : Forces 14 118 11 [3,1,0,0,10,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step41383 : Forces 14 118 11 [3,1,0,0,0,5,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step41384 : Forces 14 118 11 [3,1,0,0,0,5,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step41385 : Forces 14 118 11 [3,1,0,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22141 : Forces 14 118 10 [3,1,0,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step41379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41380⟩, step41381⟩, step41382⟩, True.intro⟩, step41383⟩, True.intro⟩, step41384⟩, step41385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11992 : Forces 14 118 9 [3,1,0,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step22134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22135⟩, step22136⟩, step22137⟩, True.intro⟩, step22138⟩, True.intro⟩, step22139⟩, step22140⟩, step22141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5115 : Forces 14 118 8 [3,1,0,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step11992
  decide +kernel

end Pure14L118
