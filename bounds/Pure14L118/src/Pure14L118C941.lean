import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40758 : Forces 14 118 11 [1,6,8,0,0,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step40759 : Forces 14 118 11 [1,6,8,10,0,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step78348 : Forces 14 118 12 [1,6,8,0,10,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78349 : Forces 14 118 12 [1,6,8,11,10,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46d929072a418a1cc40c61863083182),(1,p 0xd9ab51b5ca41ca9062873103186),(3,p 0xd9ab51b5ca41c99062873103186),(1,p 0xd9ab51b54a41c99062873103186),(1,p 0x6cd5a8daa520e4483143188),(1,p 0x6cd5a8baa520e4483143188),(4,p 0x366ad4555210722398a),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step126377 : Forces 14 118 13 [1,6,8,0,10,11,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126378 : Forces 14 118 13 [1,6,8,12,10,11,9,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step126379 : Forces 14 118 13 [1,6,8,0,10,11,9,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157543 : Forces 14 118 14 [1,6,8,0,10,11,9,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157544 : Forces 14 118 14 [1,6,8,13,10,11,9,0,12,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186293 : Forces 14 118 18 [1,6,8,0,10,11,9,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186294 : Forces 14 118 18 [1,6,8,17,10,11,9,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186295 : Forces 14 118 18 [1,6,8,0,10,11,9,13,12,4,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step184553 : Forces 14 118 17 [1,6,8,0,10,11,9,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180172 : Forces 14 118 16 [1,6,8,0,10,11,9,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184553
  decide +kernel

theorem step172298 : Forces 14 118 15 [1,6,8,0,10,11,9,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180172
  decide +kernel

theorem step157545 : Forces 14 118 14 [1,6,8,0,10,11,9,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172298
  decide +kernel

theorem step157546 : Forces 14 118 14 [1,6,8,0,10,11,9,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126380 : Forces 14 118 13 [1,6,8,0,10,11,9,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157545⟩, True.intro⟩, True.intro⟩, step157546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126381 : Forces 14 118 13 [1,6,8,0,10,11,9,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78350 : Forces 14 118 12 [1,6,8,0,10,11,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126379⟩, step126380⟩, True.intro⟩, step126381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126382 : Forces 14 118 13 [1,6,8,0,10,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126383 : Forces 14 118 13 [1,6,8,12,10,0,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step157547 : Forces 14 118 14 [1,6,8,0,10,12,9,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157548 : Forces 14 118 14 [1,6,8,13,10,12,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184554 : Forces 14 118 17 [1,6,8,0,10,12,9,11,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184555 : Forces 14 118 17 [1,6,8,16,10,12,9,11,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step184556 : Forces 14 118 17 [1,6,8,0,10,12,9,11,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180173 : Forces 14 118 16 [1,6,8,0,10,12,9,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172299 : Forces 14 118 15 [1,6,8,0,10,12,9,11,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180173
  decide +kernel

theorem step157549 : Forces 14 118 14 [1,6,8,0,10,12,9,11,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172299
  decide +kernel

theorem step157550 : Forces 14 118 14 [1,6,8,0,10,12,9,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step126384 : Forces 14 118 13 [1,6,8,0,10,12,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157549⟩, True.intro⟩, step157550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157551 : Forces 14 118 14 [1,6,8,0,10,0,9,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step157552 : Forces 14 118 14 [1,6,8,13,10,0,9,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step157553 : Forces 14 118 14 [1,6,8,0,10,13,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157554 : Forces 14 118 14 [1,6,8,0,10,0,9,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126385 : Forces 14 118 13 [1,6,8,0,10,0,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157552⟩, True.intro⟩, step157553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126386 : Forces 14 118 13 [1,6,8,0,10,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78351 : Forces 14 118 12 [1,6,8,0,10,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126383⟩, True.intro⟩, step126384⟩, True.intro⟩, True.intro⟩, step126385⟩, True.intro⟩, step126386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78352 : Forces 14 118 12 [1,6,8,0,10,0,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78353 : Forces 14 118 12 [1,6,8,0,10,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40760 : Forces 14 118 11 [1,6,8,0,10,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78349⟩, True.intro⟩, step78350⟩, True.intro⟩, step78351⟩, step78352⟩, True.intro⟩, step78353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78354 : Forces 14 118 12 [1,6,8,0,0,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78355 : Forces 14 118 12 [1,6,8,11,0,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step126387 : Forces 14 118 13 [1,6,8,0,11,10,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126388 : Forces 14 118 13 [1,6,8,12,11,10,9,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step126389 : Forces 14 118 13 [1,6,8,0,11,10,9,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157555 : Forces 14 118 14 [1,6,8,0,11,10,9,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157556 : Forces 14 118 14 [1,6,8,13,11,10,9,0,12,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186296 : Forces 14 118 18 [1,6,8,0,11,10,9,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186297 : Forces 14 118 18 [1,6,8,17,11,10,9,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186298 : Forces 14 118 18 [1,6,8,0,11,10,9,13,12,4,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step184557 : Forces 14 118 17 [1,6,8,0,11,10,9,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180174 : Forces 14 118 16 [1,6,8,0,11,10,9,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184557
  decide +kernel

theorem step172300 : Forces 14 118 15 [1,6,8,0,11,10,9,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180174
  decide +kernel

theorem step157557 : Forces 14 118 14 [1,6,8,0,11,10,9,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172300
  decide +kernel

theorem step157558 : Forces 14 118 14 [1,6,8,0,11,10,9,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126390 : Forces 14 118 13 [1,6,8,0,11,10,9,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157557⟩, True.intro⟩, True.intro⟩, step157558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126391 : Forces 14 118 13 [1,6,8,0,11,10,9,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78356 : Forces 14 118 12 [1,6,8,0,11,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126389⟩, step126390⟩, True.intro⟩, step126391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126392 : Forces 14 118 13 [1,6,8,0,0,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126393 : Forces 14 118 13 [1,6,8,12,0,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step157559 : Forces 14 118 14 [1,6,8,0,12,10,9,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157560 : Forces 14 118 14 [1,6,8,13,12,10,9,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step184558 : Forces 14 118 17 [1,6,8,0,12,10,9,11,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184559 : Forces 14 118 17 [1,6,8,16,12,10,9,11,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step184560 : Forces 14 118 17 [1,6,8,0,12,10,9,11,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step180175 : Forces 14 118 16 [1,6,8,0,12,10,9,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172301 : Forces 14 118 15 [1,6,8,0,12,10,9,11,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180175
  decide +kernel

theorem step157561 : Forces 14 118 14 [1,6,8,0,12,10,9,11,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172301
  decide +kernel

theorem step157562 : Forces 14 118 14 [1,6,8,0,12,10,9,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step126394 : Forces 14 118 13 [1,6,8,0,12,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157561⟩, True.intro⟩, step157562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157563 : Forces 14 118 14 [1,6,8,0,0,10,9,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step157564 : Forces 14 118 14 [1,6,8,13,0,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step157565 : Forces 14 118 14 [1,6,8,0,13,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157566 : Forces 14 118 14 [1,6,8,0,0,10,9,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126395 : Forces 14 118 13 [1,6,8,0,0,10,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157564⟩, step157565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126396 : Forces 14 118 13 [1,6,8,0,0,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78357 : Forces 14 118 12 [1,6,8,0,0,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126393⟩, step126394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126395⟩, True.intro⟩, step126396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78358 : Forces 14 118 12 [1,6,8,0,0,10,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78359 : Forces 14 118 12 [1,6,8,0,0,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40761 : Forces 14 118 11 [1,6,8,0,0,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78355⟩, step78356⟩, True.intro⟩, True.intro⟩, step78357⟩, step78358⟩, True.intro⟩, step78359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78360 : Forces 14 118 12 [1,6,8,0,0,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step78361 : Forces 14 118 12 [1,6,8,11,0,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step126397 : Forces 14 118 13 [1,6,8,0,11,0,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126398 : Forces 14 118 13 [1,6,8,12,11,0,9,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step157567 : Forces 14 118 14 [1,6,8,0,11,12,9,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157568 : Forces 14 118 14 [1,6,8,13,11,12,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157569 : Forces 14 118 14 [1,6,8,0,11,12,9,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157570 : Forces 14 118 14 [1,6,8,0,11,12,9,10,0,4,13,3,2] [] Required := by
  refine priced 10008 [(313,p 0x366a50312712930949488c41852082902),(1250,p 0x2a4a502527162106),(2500,p 0x2108)] ?_
  decide +kernel

theorem step126399 : Forces 14 118 13 [1,6,8,0,11,12,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157569⟩, True.intro⟩, step157570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126400 : Forces 14 118 13 [1,6,8,0,11,0,9,10,12,4,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a85ad244731458a41842082102),(1428,p 0x63182108)] ?_
  decide +kernel

theorem step126401 : Forces 14 118 13 [1,6,8,0,11,0,9,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78362 : Forces 14 118 12 [1,6,8,0,11,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126398⟩, True.intro⟩, step126399⟩, True.intro⟩, True.intro⟩, step126400⟩, True.intro⟩, step126401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126402 : Forces 14 118 13 [1,6,8,0,0,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126403 : Forces 14 118 13 [1,6,8,12,0,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step157571 : Forces 14 118 14 [1,6,8,0,12,11,9,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157572 : Forces 14 118 14 [1,6,8,13,12,11,9,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step157573 : Forces 14 118 14 [1,6,8,0,12,11,9,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157574 : Forces 14 118 14 [1,6,8,0,12,11,9,10,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step126404 : Forces 14 118 13 [1,6,8,0,12,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157573⟩, True.intro⟩, step157574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126405 : Forces 14 118 13 [1,6,8,0,0,11,9,10,12,4,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x366ad42d691e58841842082102),(2857,p 0x162108)] ?_
  decide +kernel

theorem step126406 : Forces 14 118 13 [1,6,8,0,0,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78363 : Forces 14 118 12 [1,6,8,0,0,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126403⟩, step126404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126405⟩, True.intro⟩, step126406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78364 : Forces 14 118 12 [1,6,8,0,0,0,9,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78365 : Forces 14 118 12 [1,6,8,0,0,0,9,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40762 : Forces 14 118 11 [1,6,8,0,0,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78361⟩, step78362⟩, step78363⟩, True.intro⟩, True.intro⟩, step78364⟩, True.intro⟩, step78365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40763 : Forces 14 118 11 [1,6,8,0,0,0,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40764 : Forces 14 118 11 [1,6,8,0,0,0,9,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21803 : Forces 14 118 10 [1,6,8,0,0,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40759⟩, step40760⟩, step40761⟩, True.intro⟩, step40762⟩, step40763⟩, True.intro⟩, step40764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40765 : Forces 14 118 11 [1,6,8,0,0,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40766 : Forces 14 118 11 [1,6,8,10,0,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step78366 : Forces 14 118 12 [1,6,8,0,10,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78367 : Forces 14 118 12 [1,6,8,11,10,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step126407 : Forces 14 118 13 [1,6,8,0,10,11,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126408 : Forces 14 118 13 [1,6,8,12,10,11,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126409 : Forces 14 118 13 [1,6,8,0,10,11,12,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126410 : Forces 14 118 13 [1,6,8,0,10,11,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step126411 : Forces 14 118 13 [1,6,8,0,10,11,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78368 : Forces 14 118 12 [1,6,8,0,10,11,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126408⟩, True.intro⟩, True.intro⟩, step126409⟩, True.intro⟩, step126410⟩, True.intro⟩, step126411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126412 : Forces 14 118 13 [1,6,8,0,10,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126413 : Forces 14 118 13 [1,6,8,12,10,0,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step157575 : Forces 14 118 14 [1,6,8,0,10,12,11,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157576 : Forces 14 118 14 [1,6,8,13,10,12,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step157577 : Forces 14 118 14 [1,6,8,0,10,12,11,9,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step157578 : Forces 14 118 14 [1,6,8,0,10,12,11,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step126414 : Forces 14 118 13 [1,6,8,0,10,12,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157577⟩, True.intro⟩, step157578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157579 : Forces 14 118 14 [1,6,8,0,10,0,11,9,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step157580 : Forces 14 118 14 [1,6,8,13,10,0,11,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186299 : Forces 14 118 18 [1,6,8,0,10,13,11,9,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186300 : Forces 14 118 18 [1,6,8,17,10,13,11,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step186301 : Forces 14 118 18 [1,6,8,0,10,13,11,9,12,4,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184561 : Forces 14 118 17 [1,6,8,0,10,13,11,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180176 : Forces 14 118 16 [1,6,8,0,10,13,11,9,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184561
  decide +kernel

theorem step172302 : Forces 14 118 15 [1,6,8,0,10,13,11,9,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180176
  decide +kernel

theorem step157581 : Forces 14 118 14 [1,6,8,0,10,13,11,9,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172302
  decide +kernel

theorem step157582 : Forces 14 118 14 [1,6,8,0,10,0,11,9,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126415 : Forces 14 118 13 [1,6,8,0,10,0,11,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157580⟩, True.intro⟩, step157581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126416 : Forces 14 118 13 [1,6,8,0,10,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78369 : Forces 14 118 12 [1,6,8,0,10,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126413⟩, True.intro⟩, step126414⟩, True.intro⟩, True.intro⟩, step126415⟩, True.intro⟩, step126416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78370 : Forces 14 118 12 [1,6,8,0,10,0,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78371 : Forces 14 118 12 [1,6,8,0,10,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40767 : Forces 14 118 11 [1,6,8,0,10,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78367⟩, True.intro⟩, step78368⟩, step78369⟩, True.intro⟩, step78370⟩, True.intro⟩, step78371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78372 : Forces 14 118 12 [1,6,8,0,0,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78373 : Forces 14 118 12 [1,6,8,11,0,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step126417 : Forces 14 118 13 [1,6,8,0,11,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126418 : Forces 14 118 13 [1,6,8,12,11,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126419 : Forces 14 118 13 [1,6,8,0,11,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126420 : Forces 14 118 13 [1,6,8,0,11,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step126421 : Forces 14 118 13 [1,6,8,0,11,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78374 : Forces 14 118 12 [1,6,8,0,11,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126418⟩, True.intro⟩, True.intro⟩, step126419⟩, True.intro⟩, step126420⟩, True.intro⟩, step126421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126422 : Forces 14 118 13 [1,6,8,0,0,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126423 : Forces 14 118 13 [1,6,8,12,0,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step157583 : Forces 14 118 14 [1,6,8,0,12,10,11,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157584 : Forces 14 118 14 [1,6,8,13,12,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157585 : Forces 14 118 14 [1,6,8,0,12,10,11,9,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step157586 : Forces 14 118 14 [1,6,8,0,12,10,11,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step126424 : Forces 14 118 13 [1,6,8,0,12,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157585⟩, True.intro⟩, step157586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126425 : Forces 14 118 13 [1,6,8,0,0,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step126426 : Forces 14 118 13 [1,6,8,0,0,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78375 : Forces 14 118 12 [1,6,8,0,0,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126423⟩, step126424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126425⟩, True.intro⟩, step126426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78376 : Forces 14 118 12 [1,6,8,0,0,10,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78377 : Forces 14 118 12 [1,6,8,0,0,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40768 : Forces 14 118 11 [1,6,8,0,0,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78373⟩, step78374⟩, True.intro⟩, step78375⟩, True.intro⟩, step78376⟩, True.intro⟩, step78377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78378 : Forces 14 118 12 [1,6,8,0,0,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step78379 : Forces 14 118 12 [1,6,8,11,0,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step126427 : Forces 14 118 13 [1,6,8,0,11,0,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126428 : Forces 14 118 13 [1,6,8,12,11,0,10,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step157587 : Forces 14 118 14 [1,6,8,0,11,12,10,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157588 : Forces 14 118 14 [1,6,8,13,11,12,10,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step157589 : Forces 14 118 14 [1,6,8,0,11,12,10,9,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step157590 : Forces 14 118 14 [1,6,8,0,11,12,10,9,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 13 22 ?_
  decide +kernel

theorem step126429 : Forces 14 118 13 [1,6,8,0,11,12,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157589⟩, True.intro⟩, step157590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126430 : Forces 14 118 13 [1,6,8,0,11,0,10,9,12,4,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a85ad244731458a41842082102),(1428,p 0x63182108)] ?_
  decide +kernel

theorem step126431 : Forces 14 118 13 [1,6,8,0,11,0,10,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78380 : Forces 14 118 12 [1,6,8,0,11,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126428⟩, True.intro⟩, step126429⟩, True.intro⟩, True.intro⟩, step126430⟩, True.intro⟩, step126431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126432 : Forces 14 118 13 [1,6,8,0,0,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126433 : Forces 14 118 13 [1,6,8,12,0,11,10,9,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step157591 : Forces 14 118 14 [1,6,8,0,12,11,10,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157592 : Forces 14 118 14 [1,6,8,13,12,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184562 : Forces 14 118 17 [1,6,8,0,12,11,10,9,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184563 : Forces 14 118 17 [1,6,8,16,12,11,10,9,13,4,0,3,2] [] Required := by
  refine collision 2 5 6 10 36 ?_
  decide +kernel

theorem step184564 : Forces 14 118 17 [1,6,8,0,12,11,10,9,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180177 : Forces 14 118 16 [1,6,8,0,12,11,10,9,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172303 : Forces 14 118 15 [1,6,8,0,12,11,10,9,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180177
  decide +kernel

theorem step157593 : Forces 14 118 14 [1,6,8,0,12,11,10,9,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172303
  decide +kernel

theorem step157594 : Forces 14 118 14 [1,6,8,0,12,11,10,9,0,4,13,3,2] [] Required := by
  refine priced 10008 [(313,p 0x366a50312712930949488c41852082902),(1250,p 0x2a4a502527162106),(2500,p 0x2108)] ?_
  decide +kernel

theorem step126434 : Forces 14 118 13 [1,6,8,0,12,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157593⟩, True.intro⟩, step157594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126435 : Forces 14 118 13 [1,6,8,0,0,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step126436 : Forces 14 118 13 [1,6,8,0,0,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78381 : Forces 14 118 12 [1,6,8,0,0,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126433⟩, step126434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126435⟩, True.intro⟩, step126436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78382 : Forces 14 118 12 [1,6,8,0,0,0,10,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78383 : Forces 14 118 12 [1,6,8,0,0,0,10,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40769 : Forces 14 118 11 [1,6,8,0,0,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78379⟩, step78380⟩, step78381⟩, True.intro⟩, True.intro⟩, step78382⟩, True.intro⟩, step78383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40770 : Forces 14 118 11 [1,6,8,0,0,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40771 : Forces 14 118 11 [1,6,8,0,0,0,0,9,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21804 : Forces 14 118 10 [1,6,8,0,0,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40766⟩, step40767⟩, step40768⟩, step40769⟩, True.intro⟩, step40770⟩, True.intro⟩, step40771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21805 : Forces 14 118 10 [1,6,8,0,0,0,0,0,9,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa99e68a41852082902),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step21806 : Forces 14 118 10 [1,6,8,0,0,0,0,0,0,4,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

end Pure14L118
