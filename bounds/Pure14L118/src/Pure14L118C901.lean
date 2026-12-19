import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11437 : Forces 14 118 9 [1,0,6,0,0,0,0,4,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39939 : Forces 14 118 11 [1,8,6,0,0,0,0,4,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step39940 : Forces 14 118 11 [1,8,6,10,0,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step76498 : Forces 14 118 12 [1,8,6,0,10,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76499 : Forces 14 118 12 [1,8,6,11,10,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step124429 : Forces 14 118 13 [1,8,6,0,10,11,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124430 : Forces 14 118 13 [1,8,6,12,10,11,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156528 : Forces 14 118 14 [1,8,6,0,10,11,12,4,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156529 : Forces 14 118 14 [1,8,6,13,10,11,12,4,0,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step186735 : Forces 14 118 19 [1,8,6,0,10,11,12,4,13,7,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186736 : Forces 14 118 19 [1,8,6,18,10,11,12,4,13,7,0,3,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step186737 : Forces 14 118 19 [1,8,6,0,10,11,12,4,13,7,18,3,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step186215 : Forces 14 118 18 [1,8,6,0,10,11,12,4,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step186735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184364 : Forces 14 118 17 [1,8,6,0,10,11,12,4,13,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186215
  decide +kernel

theorem step179891 : Forces 14 118 16 [1,8,6,0,10,11,12,4,13,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184364
  decide +kernel

theorem step171765 : Forces 14 118 15 [1,8,6,0,10,11,12,4,13,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179891
  decide +kernel

theorem step156530 : Forces 14 118 14 [1,8,6,0,10,11,12,4,13,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171765
  decide +kernel

theorem step156531 : Forces 14 118 14 [1,8,6,0,10,11,12,4,0,7,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124431 : Forces 14 118 13 [1,8,6,0,10,11,12,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step156528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156530⟩, True.intro⟩, step156531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124432 : Forces 14 118 13 [1,8,6,0,10,11,0,4,12,7,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124433 : Forces 14 118 13 [1,8,6,0,10,11,0,4,0,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step76500 : Forces 14 118 12 [1,8,6,0,10,11,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124430⟩, True.intro⟩, True.intro⟩, step124431⟩, True.intro⟩, step124432⟩, True.intro⟩, step124433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76501 : Forces 14 118 12 [1,8,6,0,10,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76502 : Forces 14 118 12 [1,8,6,0,10,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step76503 : Forces 14 118 12 [1,8,6,0,10,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39941 : Forces 14 118 11 [1,8,6,0,10,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76499⟩, True.intro⟩, step76500⟩, step76501⟩, True.intro⟩, step76502⟩, True.intro⟩, step76503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76504 : Forces 14 118 12 [1,8,6,0,0,10,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76505 : Forces 14 118 12 [1,8,6,11,0,10,0,4,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124434 : Forces 14 118 13 [1,8,6,0,11,10,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124435 : Forces 14 118 13 [1,8,6,12,11,10,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step156532 : Forces 14 118 14 [1,8,6,0,11,10,12,4,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156533 : Forces 14 118 14 [1,8,6,13,11,10,12,4,0,7,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step156534 : Forces 14 118 14 [1,8,6,0,11,10,12,4,13,7,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0x1b356a1ab48d5a068c41852082902),(833,p 0x6cd5a868a41842082102)] ?_
  decide +kernel

theorem step156535 : Forces 14 118 14 [1,8,6,0,11,10,12,4,0,7,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124436 : Forces 14 118 13 [1,8,6,0,11,10,12,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step156532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156534⟩, True.intro⟩, step156535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124437 : Forces 14 118 13 [1,8,6,0,11,10,0,4,12,7,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124438 : Forces 14 118 13 [1,8,6,0,11,10,0,4,0,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step76506 : Forces 14 118 12 [1,8,6,0,11,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124435⟩, True.intro⟩, True.intro⟩, step124436⟩, True.intro⟩, step124437⟩, True.intro⟩, step124438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76507 : Forces 14 118 12 [1,8,6,0,0,10,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76508 : Forces 14 118 12 [1,8,6,0,0,10,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step76509 : Forces 14 118 12 [1,8,6,0,0,10,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39942 : Forces 14 118 11 [1,8,6,0,0,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76505⟩, step76506⟩, True.intro⟩, step76507⟩, True.intro⟩, step76508⟩, True.intro⟩, step76509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39943 : Forces 14 118 11 [1,8,6,0,0,0,10,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39944 : Forces 14 118 11 [1,8,6,0,0,0,0,4,10,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step39945 : Forces 14 118 11 [1,8,6,0,0,0,0,4,0,7,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21403 : Forces 14 118 10 [1,8,6,0,0,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step39939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39940⟩, step39941⟩, step39942⟩, step39943⟩, True.intro⟩, step39944⟩, True.intro⟩, step39945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11438 : Forces 14 118 9 [1,8,6,0,0,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21403
  decide +kernel

theorem step11439 : Forces 14 118 9 [1,0,6,8,0,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step21404 : Forces 14 118 10 [1,0,6,0,8,0,0,4,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76510 : Forces 14 118 12 [1,9,6,0,8,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76511 : Forces 14 118 12 [1,9,6,11,8,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124439 : Forces 14 118 13 [1,9,6,0,8,11,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124440 : Forces 14 118 13 [1,9,6,12,8,11,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124441 : Forces 14 118 13 [1,9,6,0,8,11,12,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124442 : Forces 14 118 13 [1,9,6,0,8,11,0,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step124443 : Forces 14 118 13 [1,9,6,0,8,11,0,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76512 : Forces 14 118 12 [1,9,6,0,8,11,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124440⟩, True.intro⟩, True.intro⟩, step124441⟩, True.intro⟩, step124442⟩, True.intro⟩, step124443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76513 : Forces 14 118 12 [1,9,6,0,8,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76514 : Forces 14 118 12 [1,9,6,0,8,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76515 : Forces 14 118 12 [1,9,6,0,8,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39946 : Forces 14 118 11 [1,9,6,0,8,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76511⟩, True.intro⟩, step76512⟩, step76513⟩, True.intro⟩, step76514⟩, True.intro⟩, step76515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21405 : Forces 14 118 10 [1,9,6,0,8,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39946
  decide +kernel

theorem step21406 : Forces 14 118 10 [1,0,6,9,8,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21407 : Forces 14 118 10 [1,0,6,0,8,9,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21408 : Forces 14 118 10 [1,0,6,0,8,0,9,4,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21409 : Forces 14 118 10 [1,0,6,0,8,0,0,4,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21410 : Forces 14 118 10 [1,0,6,0,8,0,0,4,0,7,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11440 : Forces 14 118 9 [1,0,6,0,8,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21405⟩, True.intro⟩, step21406⟩, True.intro⟩, step21407⟩, step21408⟩, True.intro⟩, step21409⟩, True.intro⟩, step21410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21411 : Forces 14 118 10 [1,0,6,0,0,8,0,4,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76516 : Forces 14 118 12 [1,9,6,0,0,8,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76517 : Forces 14 118 12 [1,9,6,11,0,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124444 : Forces 14 118 13 [1,9,6,0,11,8,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124445 : Forces 14 118 13 [1,9,6,12,11,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124446 : Forces 14 118 13 [1,9,6,0,11,8,12,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124447 : Forces 14 118 13 [1,9,6,0,11,8,0,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step124448 : Forces 14 118 13 [1,9,6,0,11,8,0,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76518 : Forces 14 118 12 [1,9,6,0,11,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124445⟩, True.intro⟩, True.intro⟩, step124446⟩, True.intro⟩, step124447⟩, True.intro⟩, step124448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76519 : Forces 14 118 12 [1,9,6,0,0,8,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76520 : Forces 14 118 12 [1,9,6,0,0,8,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76521 : Forces 14 118 12 [1,9,6,0,0,8,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39947 : Forces 14 118 11 [1,9,6,0,0,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76517⟩, step76518⟩, True.intro⟩, step76519⟩, True.intro⟩, step76520⟩, True.intro⟩, step76521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21412 : Forces 14 118 10 [1,9,6,0,0,8,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39947
  decide +kernel

theorem step21413 : Forces 14 118 10 [1,0,6,9,0,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21414 : Forces 14 118 10 [1,0,6,0,9,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21415 : Forces 14 118 10 [1,0,6,0,0,8,9,4,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21416 : Forces 14 118 10 [1,0,6,0,0,8,0,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21417 : Forces 14 118 10 [1,0,6,0,0,8,0,4,0,7,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11441 : Forces 14 118 9 [1,0,6,0,0,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21412⟩, True.intro⟩, step21413⟩, step21414⟩, True.intro⟩, step21415⟩, True.intro⟩, step21416⟩, True.intro⟩, step21417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11442 : Forces 14 118 9 [1,0,6,0,0,0,8,4,0,7,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11443 : Forces 14 118 9 [1,0,6,0,0,0,0,4,8,7,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step11444 : Forces 14 118 9 [1,0,6,0,0,0,0,4,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x366a505554cf1c831a3082),(31,p 0x365a505554cf1c831a3082),(427,p 0x36525055344d1883162882),(183,p 0x3252504d344d1883162882),(183,p 0x2a52504d144b1483122082),(122,p 0x2a52504d13cb1483122082),(609,p 0x2a4a5044f34910830e1882),(61,p 0x4a523cd14a50e1882)] ?_
  decide +kernel

theorem step4836 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11438⟩, True.intro⟩, step11439⟩, step11440⟩, step11441⟩, step11442⟩, True.intro⟩, step11443⟩, True.intro⟩, step11444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4837 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 10004 [(556,p 0xdb66a5055344d1883162882),(277,p 0xda64a5045134b14830e1882),(186,p 0xca64a5045134b10830e1882),(185,p 0xba64a5045134b10830e1882),(370,p 0xaa64a5045134b10830e1882),(185,p 0xaa64a5044f34b10830e1882),(185,p 0xaa64a5044d34b10830e1882)] ?_
  decide +kernel

theorem step4838 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a505534472906962882),(2,p 0x36daa52504d13c62904922082),(2,p 0xdaa99294113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21418 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step21419 : Forces 14 118 10 [1,7,9,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0xdb6a9494154d11ca40c51852882942),(667,p 0x36daa52504d13462902946),(111,p 0x36aaa4a504d13452902946),(111,p 0x94a4318c)] ?_
  decide +kernel

theorem step39948 : Forces 14 118 11 [1,7,0,6,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step39949 : Forces 14 118 11 [1,7,10,6,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step39950 : Forces 14 118 11 [1,7,0,6,9,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step76522 : Forces 14 118 12 [1,7,0,6,9,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76523 : Forces 14 118 12 [1,7,11,6,9,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step76524 : Forces 14 118 12 [1,7,0,6,9,11,10,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(317,p 0x1b6db35281493894984a4a34518828c2),(477,p 0xdb6a94940949c4a4c2c418820c2),(476,p 0x6db54a4a04a4e2c418820c2),(159,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step76525 : Forces 14 118 12 [1,7,0,6,9,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step76526 : Forces 14 118 12 [1,7,0,6,9,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 5000 [(345,p 0x366ad46cc4a0524e4c8314418834518828c2),(86,p 0x366ad454a4a04a4e44831439882c518828c2),(86,p 0x366ad454a4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step76527 : Forces 14 118 12 [1,7,0,6,9,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39951 : Forces 14 118 11 [1,7,0,6,9,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76523⟩, True.intro⟩, True.intro⟩, step76524⟩, True.intro⟩, True.intro⟩, step76525⟩, step76526⟩, step76527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39952 : Forces 14 118 11 [1,7,0,6,9,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10004 [(345,p 0x6db35491aa4154c9314418834618830c2),(345,p 0x6db35491aa4154c9314418834518828c2),(115,p 0x6db294914a41344731431882c518828c2),(344,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step39953 : Forces 14 118 11 [1,7,0,6,9,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344831431882c418820c2),(1,p 0x6cd5a8a94941344631431882c418820c2)] ?_
  decide +kernel

theorem step39954 : Forces 14 118 11 [1,7,0,6,9,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step21420 : Forces 14 118 10 [1,7,0,6,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39949⟩, True.intro⟩, True.intro⟩, step39950⟩, step39951⟩, True.intro⟩, step39952⟩, step39953⟩, step39954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39955 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step39956 : Forces 14 118 11 [1,7,10,6,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step39957 : Forces 14 118 11 [1,7,0,6,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step76528 : Forces 14 118 12 [1,7,0,6,0,9,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step76529 : Forces 14 118 12 [1,7,11,6,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step76530 : Forces 14 118 12 [1,7,0,6,11,9,10,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(317,p 0x1b6db35281493894984a4a34518828c2),(477,p 0xdb6a94940949c4a4c2c418820c2),(476,p 0x6db54a4a04a4e2c418820c2),(159,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step124449 : Forces 14 118 13 [1,7,0,6,0,9,10,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124450 : Forces 14 118 13 [1,7,12,6,0,9,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step124451 : Forces 14 118 13 [1,7,0,6,12,9,10,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step124452 : Forces 14 118 13 [1,7,0,6,0,9,10,4,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step124453 : Forces 14 118 13 [1,7,0,6,0,9,10,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76531 : Forces 14 118 12 [1,7,0,6,0,9,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124450⟩, True.intro⟩, step124451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124452⟩, step124453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76532 : Forces 14 118 12 [1,7,0,6,0,9,10,4,0,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0524e292626414834618830c2),(1000,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step76533 : Forces 14 118 12 [1,7,0,6,0,9,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39958 : Forces 14 118 11 [1,7,0,6,0,9,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76529⟩, True.intro⟩, step76530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76531⟩, step76532⟩, step76533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76534 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step76535 : Forces 14 118 12 [1,7,11,6,0,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step76536 : Forces 14 118 12 [1,7,0,6,11,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step124454 : Forces 14 118 13 [1,7,0,6,0,9,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124455 : Forces 14 118 13 [1,7,12,6,0,9,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step124456 : Forces 14 118 13 [1,7,0,6,12,9,11,4,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step124457 : Forces 14 118 13 [1,7,0,6,0,9,11,4,10,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124458 : Forces 14 118 13 [1,7,0,6,0,9,11,4,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76537 : Forces 14 118 12 [1,7,0,6,0,9,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124455⟩, True.intro⟩, step124456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124457⟩, step124458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76538 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76539 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39959 : Forces 14 118 11 [1,7,0,6,0,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76535⟩, True.intro⟩, step76536⟩, True.intro⟩, step76537⟩, True.intro⟩, True.intro⟩, step76538⟩, step76539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39960 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step76540 : Forces 14 118 12 [1,7,0,6,0,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76541 : Forces 14 118 12 [1,7,11,6,0,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step124459 : Forces 14 118 13 [1,7,0,6,11,9,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124460 : Forces 14 118 13 [1,7,12,6,11,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step124461 : Forces 14 118 13 [1,7,0,6,11,9,12,4,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b54a4a04a4e2c418820c2),(1,p 0x154c94a018c6),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step124462 : Forces 14 118 13 [1,7,0,6,11,9,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step124463 : Forces 14 118 13 [1,7,0,6,11,9,0,4,0,12,10,3,2] [] Required := by
  refine priced 5000 [(263,p 0x6cd4a0a92730839441c834518828c2),(395,p 0x2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step76542 : Forces 14 118 12 [1,7,0,6,11,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step124459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124461⟩, True.intro⟩, step124462⟩, step124463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76543 : Forces 14 118 12 [1,7,0,6,0,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76544 : Forces 14 118 12 [1,7,0,6,0,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76545 : Forces 14 118 12 [1,7,0,6,0,9,0,4,0,11,10,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39961 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76541⟩, True.intro⟩, step76542⟩, True.intro⟩, step76543⟩, True.intro⟩, step76544⟩, step76545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21421 : Forces 14 118 10 [1,7,0,6,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39956⟩, True.intro⟩, step39957⟩, True.intro⟩, step39958⟩, True.intro⟩, step39959⟩, step39960⟩, step39961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
