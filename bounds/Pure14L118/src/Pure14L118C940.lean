import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40744 : Forces 14 118 11 [1,6,8,0,9,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step40745 : Forces 14 118 11 [1,6,8,10,9,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step78312 : Forces 14 118 12 [1,6,8,0,9,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78313 : Forces 14 118 12 [1,6,8,11,9,10,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step126317 : Forces 14 118 13 [1,6,8,0,9,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126318 : Forces 14 118 13 [1,6,8,12,9,10,11,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step157467 : Forces 14 118 14 [1,6,8,0,9,10,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157468 : Forces 14 118 14 [1,6,8,13,9,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184522 : Forces 14 118 17 [1,6,8,0,9,10,11,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184523 : Forces 14 118 17 [1,6,8,16,9,10,11,12,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step184524 : Forces 14 118 17 [1,6,8,0,9,10,11,12,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180157 : Forces 14 118 16 [1,6,8,0,9,10,11,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172283 : Forces 14 118 15 [1,6,8,0,9,10,11,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180157
  decide +kernel

theorem step157469 : Forces 14 118 14 [1,6,8,0,9,10,11,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172283
  decide +kernel

theorem step157470 : Forces 14 118 14 [1,6,8,0,9,10,11,12,0,4,13,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a42108)] ?_
  decide +kernel

theorem step126319 : Forces 14 118 13 [1,6,8,0,9,10,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157469⟩, True.intro⟩, step157470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157471 : Forces 14 118 14 [1,6,8,0,9,10,11,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157472 : Forces 14 118 14 [1,6,8,13,9,10,11,0,12,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186272 : Forces 14 118 18 [1,6,8,0,9,10,11,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186273 : Forces 14 118 18 [1,6,8,17,9,10,11,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186274 : Forces 14 118 18 [1,6,8,0,9,10,11,13,12,4,17,3,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step184525 : Forces 14 118 17 [1,6,8,0,9,10,11,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180158 : Forces 14 118 16 [1,6,8,0,9,10,11,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184525
  decide +kernel

theorem step172284 : Forces 14 118 15 [1,6,8,0,9,10,11,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180158
  decide +kernel

theorem step157473 : Forces 14 118 14 [1,6,8,0,9,10,11,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172284
  decide +kernel

theorem step157474 : Forces 14 118 14 [1,6,8,0,9,10,11,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126320 : Forces 14 118 13 [1,6,8,0,9,10,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157473⟩, True.intro⟩, True.intro⟩, step157474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126321 : Forces 14 118 13 [1,6,8,0,9,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78314 : Forces 14 118 12 [1,6,8,0,9,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126319⟩, step126320⟩, True.intro⟩, step126321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126322 : Forces 14 118 13 [1,6,8,0,9,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126323 : Forces 14 118 13 [1,6,8,12,9,10,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157475 : Forces 14 118 14 [1,6,8,0,9,10,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157476 : Forces 14 118 14 [1,6,8,13,9,10,12,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step184526 : Forces 14 118 17 [1,6,8,0,9,10,12,11,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184527 : Forces 14 118 17 [1,6,8,16,9,10,12,11,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step184528 : Forces 14 118 17 [1,6,8,0,9,10,12,11,13,4,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step180159 : Forces 14 118 16 [1,6,8,0,9,10,12,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172285 : Forces 14 118 15 [1,6,8,0,9,10,12,11,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180159
  decide +kernel

theorem step157477 : Forces 14 118 14 [1,6,8,0,9,10,12,11,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172285
  decide +kernel

theorem step157478 : Forces 14 118 14 [1,6,8,0,9,10,12,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 13 22 ?_
  decide +kernel

theorem step126324 : Forces 14 118 13 [1,6,8,0,9,10,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157477⟩, True.intro⟩, step157478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157479 : Forces 14 118 14 [1,6,8,0,9,10,0,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157480 : Forces 14 118 14 [1,6,8,13,9,10,0,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step157481 : Forces 14 118 14 [1,6,8,0,9,10,13,11,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step157482 : Forces 14 118 14 [1,6,8,0,9,10,0,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126325 : Forces 14 118 13 [1,6,8,0,9,10,0,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157480⟩, True.intro⟩, True.intro⟩, step157481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126326 : Forces 14 118 13 [1,6,8,0,9,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78315 : Forces 14 118 12 [1,6,8,0,9,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126323⟩, True.intro⟩, True.intro⟩, step126324⟩, True.intro⟩, step126325⟩, True.intro⟩, step126326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78316 : Forces 14 118 12 [1,6,8,0,9,10,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78317 : Forces 14 118 12 [1,6,8,0,9,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40746 : Forces 14 118 11 [1,6,8,0,9,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78313⟩, True.intro⟩, True.intro⟩, step78314⟩, step78315⟩, step78316⟩, True.intro⟩, step78317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78318 : Forces 14 118 12 [1,6,8,0,9,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78319 : Forces 14 118 12 [1,6,8,11,9,0,10,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step126327 : Forces 14 118 13 [1,6,8,0,9,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126328 : Forces 14 118 13 [1,6,8,12,9,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step157483 : Forces 14 118 14 [1,6,8,0,9,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157484 : Forces 14 118 14 [1,6,8,13,9,11,10,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step184529 : Forces 14 118 17 [1,6,8,0,9,11,10,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184530 : Forces 14 118 17 [1,6,8,16,9,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step184531 : Forces 14 118 17 [1,6,8,0,9,11,10,12,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180160 : Forces 14 118 16 [1,6,8,0,9,11,10,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172286 : Forces 14 118 15 [1,6,8,0,9,11,10,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180160
  decide +kernel

theorem step157485 : Forces 14 118 14 [1,6,8,0,9,11,10,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172286
  decide +kernel

theorem step157486 : Forces 14 118 14 [1,6,8,0,9,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126329 : Forces 14 118 13 [1,6,8,0,9,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157485⟩, True.intro⟩, step157486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157487 : Forces 14 118 14 [1,6,8,0,9,11,10,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157488 : Forces 14 118 14 [1,6,8,13,9,11,10,0,12,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186275 : Forces 14 118 18 [1,6,8,0,9,11,10,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186276 : Forces 14 118 18 [1,6,8,17,9,11,10,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186277 : Forces 14 118 18 [1,6,8,0,9,11,10,13,12,4,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184532 : Forces 14 118 17 [1,6,8,0,9,11,10,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180161 : Forces 14 118 16 [1,6,8,0,9,11,10,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184532
  decide +kernel

theorem step172287 : Forces 14 118 15 [1,6,8,0,9,11,10,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180161
  decide +kernel

theorem step157489 : Forces 14 118 14 [1,6,8,0,9,11,10,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172287
  decide +kernel

theorem step157490 : Forces 14 118 14 [1,6,8,0,9,11,10,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126330 : Forces 14 118 13 [1,6,8,0,9,11,10,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157489⟩, True.intro⟩, True.intro⟩, step157490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126331 : Forces 14 118 13 [1,6,8,0,9,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78320 : Forces 14 118 12 [1,6,8,0,9,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126329⟩, step126330⟩, True.intro⟩, step126331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126332 : Forces 14 118 13 [1,6,8,0,9,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126333 : Forces 14 118 13 [1,6,8,12,9,0,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126334 : Forces 14 118 13 [1,6,8,0,9,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126335 : Forces 14 118 13 [1,6,8,0,9,0,10,11,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step126336 : Forces 14 118 13 [1,6,8,0,9,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78321 : Forces 14 118 12 [1,6,8,0,9,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126333⟩, True.intro⟩, step126334⟩, True.intro⟩, True.intro⟩, step126335⟩, True.intro⟩, step126336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78322 : Forces 14 118 12 [1,6,8,0,9,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78323 : Forces 14 118 12 [1,6,8,0,9,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40747 : Forces 14 118 11 [1,6,8,0,9,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78319⟩, True.intro⟩, step78320⟩, True.intro⟩, step78321⟩, step78322⟩, True.intro⟩, step78323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78324 : Forces 14 118 12 [1,6,8,0,9,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78325 : Forces 14 118 12 [1,6,8,11,9,0,0,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step126337 : Forces 14 118 13 [1,6,8,0,9,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126338 : Forces 14 118 13 [1,6,8,12,9,11,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step157491 : Forces 14 118 14 [1,6,8,0,9,11,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157492 : Forces 14 118 14 [1,6,8,13,9,11,12,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step157493 : Forces 14 118 14 [1,6,8,0,9,11,12,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step157494 : Forces 14 118 14 [1,6,8,0,9,11,12,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126339 : Forces 14 118 13 [1,6,8,0,9,11,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157493⟩, True.intro⟩, step157494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157495 : Forces 14 118 14 [1,6,8,0,9,11,0,10,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157496 : Forces 14 118 14 [1,6,8,13,9,11,0,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step186278 : Forces 14 118 18 [1,6,8,0,9,11,13,10,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186279 : Forces 14 118 18 [1,6,8,17,9,11,13,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step186280 : Forces 14 118 18 [1,6,8,0,9,11,13,10,12,4,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step184533 : Forces 14 118 17 [1,6,8,0,9,11,13,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180162 : Forces 14 118 16 [1,6,8,0,9,11,13,10,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184533
  decide +kernel

theorem step172288 : Forces 14 118 15 [1,6,8,0,9,11,13,10,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180162
  decide +kernel

theorem step157497 : Forces 14 118 14 [1,6,8,0,9,11,13,10,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172288
  decide +kernel

theorem step157498 : Forces 14 118 14 [1,6,8,0,9,11,0,10,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126340 : Forces 14 118 13 [1,6,8,0,9,11,0,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157496⟩, True.intro⟩, True.intro⟩, step157497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126341 : Forces 14 118 13 [1,6,8,0,9,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78326 : Forces 14 118 12 [1,6,8,0,9,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126338⟩, True.intro⟩, True.intro⟩, step126339⟩, True.intro⟩, step126340⟩, True.intro⟩, step126341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126342 : Forces 14 118 13 [1,6,8,0,9,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126343 : Forces 14 118 13 [1,6,8,12,9,0,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126344 : Forces 14 118 13 [1,6,8,0,9,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126345 : Forces 14 118 13 [1,6,8,0,9,0,11,10,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step126346 : Forces 14 118 13 [1,6,8,0,9,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78327 : Forces 14 118 12 [1,6,8,0,9,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126343⟩, True.intro⟩, step126344⟩, True.intro⟩, True.intro⟩, step126345⟩, True.intro⟩, step126346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78328 : Forces 14 118 12 [1,6,8,0,9,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78329 : Forces 14 118 12 [1,6,8,0,9,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40748 : Forces 14 118 11 [1,6,8,0,9,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78325⟩, True.intro⟩, step78326⟩, step78327⟩, True.intro⟩, step78328⟩, True.intro⟩, step78329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40749 : Forces 14 118 11 [1,6,8,0,9,0,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40750 : Forces 14 118 11 [1,6,8,0,9,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21801 : Forces 14 118 10 [1,6,8,0,9,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40745⟩, True.intro⟩, step40746⟩, step40747⟩, step40748⟩, step40749⟩, True.intro⟩, step40750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40751 : Forces 14 118 11 [1,6,8,0,0,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step40752 : Forces 14 118 11 [1,6,8,10,0,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8baaa90730f18a40a51852882942),(967,p 0x1b356a2aaa641cc3c62902946),(323,p 0xd9ab5155511ce61a2948),(645,p 0x1544739c294a),(323,p 0x94a439ce)] ?_
  decide +kernel

theorem step78330 : Forces 14 118 12 [1,6,8,0,10,9,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78331 : Forces 14 118 12 [1,6,8,11,10,9,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step126347 : Forces 14 118 13 [1,6,8,0,10,9,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126348 : Forces 14 118 13 [1,6,8,12,10,9,11,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step157499 : Forces 14 118 14 [1,6,8,0,10,9,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157500 : Forces 14 118 14 [1,6,8,13,10,9,11,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step184534 : Forces 14 118 17 [1,6,8,0,10,9,11,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184535 : Forces 14 118 17 [1,6,8,16,10,9,11,12,13,4,0,3,2] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step184536 : Forces 14 118 17 [1,6,8,0,10,9,11,12,13,4,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step180163 : Forces 14 118 16 [1,6,8,0,10,9,11,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172289 : Forces 14 118 15 [1,6,8,0,10,9,11,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180163
  decide +kernel

theorem step157501 : Forces 14 118 14 [1,6,8,0,10,9,11,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172289
  decide +kernel

theorem step157502 : Forces 14 118 14 [1,6,8,0,10,9,11,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step126349 : Forces 14 118 13 [1,6,8,0,10,9,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157501⟩, True.intro⟩, step157502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157503 : Forces 14 118 14 [1,6,8,0,10,9,11,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157504 : Forces 14 118 14 [1,6,8,13,10,9,11,0,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step186281 : Forces 14 118 18 [1,6,8,0,10,9,11,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186282 : Forces 14 118 18 [1,6,8,17,10,9,11,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186283 : Forces 14 118 18 [1,6,8,0,10,9,11,13,12,4,17,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step184537 : Forces 14 118 17 [1,6,8,0,10,9,11,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180164 : Forces 14 118 16 [1,6,8,0,10,9,11,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184537
  decide +kernel

theorem step172290 : Forces 14 118 15 [1,6,8,0,10,9,11,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180164
  decide +kernel

theorem step157505 : Forces 14 118 14 [1,6,8,0,10,9,11,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172290
  decide +kernel

theorem step157506 : Forces 14 118 14 [1,6,8,0,10,9,11,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126350 : Forces 14 118 13 [1,6,8,0,10,9,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157505⟩, True.intro⟩, True.intro⟩, step157506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126351 : Forces 14 118 13 [1,6,8,0,10,9,11,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78332 : Forces 14 118 12 [1,6,8,0,10,9,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126349⟩, step126350⟩, True.intro⟩, step126351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126352 : Forces 14 118 13 [1,6,8,0,10,9,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126353 : Forces 14 118 13 [1,6,8,12,10,9,0,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step157507 : Forces 14 118 14 [1,6,8,0,10,9,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157508 : Forces 14 118 14 [1,6,8,13,10,9,12,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step184538 : Forces 14 118 17 [1,6,8,0,10,9,12,11,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184539 : Forces 14 118 17 [1,6,8,16,10,9,12,11,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step184540 : Forces 14 118 17 [1,6,8,0,10,9,12,11,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180165 : Forces 14 118 16 [1,6,8,0,10,9,12,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172291 : Forces 14 118 15 [1,6,8,0,10,9,12,11,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180165
  decide +kernel

theorem step157509 : Forces 14 118 14 [1,6,8,0,10,9,12,11,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172291
  decide +kernel

theorem step157510 : Forces 14 118 14 [1,6,8,0,10,9,12,11,0,4,13,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a42108)] ?_
  decide +kernel

theorem step126354 : Forces 14 118 13 [1,6,8,0,10,9,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157509⟩, True.intro⟩, step157510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157511 : Forces 14 118 14 [1,6,8,0,10,9,0,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157512 : Forces 14 118 14 [1,6,8,13,10,9,0,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step186284 : Forces 14 118 18 [1,6,8,0,10,9,13,11,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186285 : Forces 14 118 18 [1,6,8,17,10,9,13,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step186286 : Forces 14 118 18 [1,6,8,0,10,9,13,11,12,4,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step184541 : Forces 14 118 17 [1,6,8,0,10,9,13,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180166 : Forces 14 118 16 [1,6,8,0,10,9,13,11,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184541
  decide +kernel

theorem step172292 : Forces 14 118 15 [1,6,8,0,10,9,13,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180166
  decide +kernel

theorem step157513 : Forces 14 118 14 [1,6,8,0,10,9,13,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172292
  decide +kernel

theorem step157514 : Forces 14 118 14 [1,6,8,0,10,9,0,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126355 : Forces 14 118 13 [1,6,8,0,10,9,0,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157512⟩, True.intro⟩, True.intro⟩, step157513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126356 : Forces 14 118 13 [1,6,8,0,10,9,0,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78333 : Forces 14 118 12 [1,6,8,0,10,9,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126353⟩, True.intro⟩, True.intro⟩, step126354⟩, True.intro⟩, step126355⟩, True.intro⟩, step126356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78334 : Forces 14 118 12 [1,6,8,0,10,9,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78335 : Forces 14 118 12 [1,6,8,0,10,9,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40753 : Forces 14 118 11 [1,6,8,0,10,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78331⟩, True.intro⟩, True.intro⟩, step78332⟩, step78333⟩, step78334⟩, True.intro⟩, step78335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78336 : Forces 14 118 12 [1,6,8,0,0,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step78337 : Forces 14 118 12 [1,6,8,11,0,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step126357 : Forces 14 118 13 [1,6,8,0,11,9,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126358 : Forces 14 118 13 [1,6,8,12,11,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step157515 : Forces 14 118 14 [1,6,8,0,11,9,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157516 : Forces 14 118 14 [1,6,8,13,11,9,10,12,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step184542 : Forces 14 118 17 [1,6,8,0,11,9,10,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184543 : Forces 14 118 17 [1,6,8,16,11,9,10,12,13,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step184544 : Forces 14 118 17 [1,6,8,0,11,9,10,12,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step180167 : Forces 14 118 16 [1,6,8,0,11,9,10,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172293 : Forces 14 118 15 [1,6,8,0,11,9,10,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180167
  decide +kernel

theorem step157517 : Forces 14 118 14 [1,6,8,0,11,9,10,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172293
  decide +kernel

theorem step157518 : Forces 14 118 14 [1,6,8,0,11,9,10,12,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126359 : Forces 14 118 13 [1,6,8,0,11,9,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157517⟩, True.intro⟩, step157518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157519 : Forces 14 118 14 [1,6,8,0,11,9,10,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157520 : Forces 14 118 14 [1,6,8,13,11,9,10,0,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step186287 : Forces 14 118 18 [1,6,8,0,11,9,10,13,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186288 : Forces 14 118 18 [1,6,8,17,11,9,10,13,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step186289 : Forces 14 118 18 [1,6,8,0,11,9,10,13,12,4,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184545 : Forces 14 118 17 [1,6,8,0,11,9,10,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180168 : Forces 14 118 16 [1,6,8,0,11,9,10,13,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184545
  decide +kernel

theorem step172294 : Forces 14 118 15 [1,6,8,0,11,9,10,13,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180168
  decide +kernel

theorem step157521 : Forces 14 118 14 [1,6,8,0,11,9,10,13,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172294
  decide +kernel

theorem step157522 : Forces 14 118 14 [1,6,8,0,11,9,10,0,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126360 : Forces 14 118 13 [1,6,8,0,11,9,10,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157521⟩, True.intro⟩, True.intro⟩, step157522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126361 : Forces 14 118 13 [1,6,8,0,11,9,10,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78338 : Forces 14 118 12 [1,6,8,0,11,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126359⟩, step126360⟩, True.intro⟩, step126361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126362 : Forces 14 118 13 [1,6,8,0,0,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step157523 : Forces 14 118 14 [1,6,8,12,0,9,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step157524 : Forces 14 118 14 [1,6,8,12,13,9,10,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step184546 : Forces 14 118 17 [1,6,8,12,0,9,10,11,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step184547 : Forces 14 118 17 [1,6,8,12,16,9,10,11,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step184548 : Forces 14 118 17 [1,6,8,12,0,9,10,11,13,4,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step180169 : Forces 14 118 16 [1,6,8,12,0,9,10,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172295 : Forces 14 118 15 [1,6,8,12,0,9,10,11,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180169
  decide +kernel

theorem step157525 : Forces 14 118 14 [1,6,8,12,0,9,10,11,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172295
  decide +kernel

theorem step157526 : Forces 14 118 14 [1,6,8,12,0,9,10,11,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step126363 : Forces 14 118 13 [1,6,8,12,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157525⟩, True.intro⟩, step157526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126364 : Forces 14 118 13 [1,6,8,0,12,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157527 : Forces 14 118 14 [1,6,8,0,0,9,10,11,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step157528 : Forces 14 118 14 [1,6,8,13,0,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step186290 : Forces 14 118 18 [1,6,8,0,13,9,10,11,12,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186291 : Forces 14 118 18 [1,6,8,17,13,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 30 ?_
  decide +kernel

theorem step186292 : Forces 14 118 18 [1,6,8,0,13,9,10,11,12,4,17,3,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step184549 : Forces 14 118 17 [1,6,8,0,13,9,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step186290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180170 : Forces 14 118 16 [1,6,8,0,13,9,10,11,12,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184549
  decide +kernel

theorem step172296 : Forces 14 118 15 [1,6,8,0,13,9,10,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180170
  decide +kernel

theorem step157529 : Forces 14 118 14 [1,6,8,0,13,9,10,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172296
  decide +kernel

theorem step157530 : Forces 14 118 14 [1,6,8,0,0,9,10,11,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126365 : Forces 14 118 13 [1,6,8,0,0,9,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157528⟩, step157529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126366 : Forces 14 118 13 [1,6,8,0,0,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78339 : Forces 14 118 12 [1,6,8,0,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126363⟩, step126364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126365⟩, True.intro⟩, step126366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78340 : Forces 14 118 12 [1,6,8,0,0,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78341 : Forces 14 118 12 [1,6,8,0,0,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40754 : Forces 14 118 11 [1,6,8,0,0,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78337⟩, step78338⟩, True.intro⟩, True.intro⟩, step78339⟩, step78340⟩, True.intro⟩, step78341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78342 : Forces 14 118 12 [1,6,8,0,0,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step78343 : Forces 14 118 12 [1,6,8,11,0,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step126367 : Forces 14 118 13 [1,6,8,0,11,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126368 : Forces 14 118 13 [1,6,8,12,11,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step157531 : Forces 14 118 14 [1,6,8,0,11,9,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157532 : Forces 14 118 14 [1,6,8,13,11,9,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184550 : Forces 14 118 17 [1,6,8,0,11,9,12,10,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184551 : Forces 14 118 17 [1,6,8,16,11,9,12,10,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step184552 : Forces 14 118 17 [1,6,8,0,11,9,12,10,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180171 : Forces 14 118 16 [1,6,8,0,11,9,12,10,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172297 : Forces 14 118 15 [1,6,8,0,11,9,12,10,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180171
  decide +kernel

theorem step157533 : Forces 14 118 14 [1,6,8,0,11,9,12,10,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172297
  decide +kernel

theorem step157534 : Forces 14 118 14 [1,6,8,0,11,9,12,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126369 : Forces 14 118 13 [1,6,8,0,11,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157533⟩, True.intro⟩, step157534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157535 : Forces 14 118 14 [1,6,8,0,11,9,0,10,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157536 : Forces 14 118 14 [1,6,8,13,11,9,0,10,12,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab48c5a0a94730839439c8),(1,p 0x1b356a1ab48b5a0a94730839439c8),(3,p 0x1b356a1ab48b5a0a92730839439c8),(1,p 0xd9ab50d5a4a92730839439c8),(1,p 0x6cd5a86ad254839841ca),(1,p 0x6cd5a85ad254839841ca),(4,p 0x366ad444839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step157537 : Forces 14 118 14 [1,6,8,0,11,9,13,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step157538 : Forces 14 118 14 [1,6,8,0,11,9,0,10,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126370 : Forces 14 118 13 [1,6,8,0,11,9,0,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157536⟩, True.intro⟩, True.intro⟩, step157537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126371 : Forces 14 118 13 [1,6,8,0,11,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78344 : Forces 14 118 12 [1,6,8,0,11,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126368⟩, True.intro⟩, True.intro⟩, step126369⟩, True.intro⟩, step126370⟩, True.intro⟩, step126371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126372 : Forces 14 118 13 [1,6,8,0,0,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126373 : Forces 14 118 13 [1,6,8,12,0,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step126374 : Forces 14 118 13 [1,6,8,0,12,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157539 : Forces 14 118 14 [1,6,8,0,0,9,11,10,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step157540 : Forces 14 118 14 [1,6,8,13,0,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157541 : Forces 14 118 14 [1,6,8,0,13,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step157542 : Forces 14 118 14 [1,6,8,0,0,9,11,10,12,4,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step126375 : Forces 14 118 13 [1,6,8,0,0,9,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157540⟩, step157541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126376 : Forces 14 118 13 [1,6,8,0,0,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78345 : Forces 14 118 12 [1,6,8,0,0,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126373⟩, step126374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126375⟩, True.intro⟩, step126376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78346 : Forces 14 118 12 [1,6,8,0,0,9,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78347 : Forces 14 118 12 [1,6,8,0,0,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40755 : Forces 14 118 11 [1,6,8,0,0,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78343⟩, step78344⟩, True.intro⟩, step78345⟩, True.intro⟩, step78346⟩, True.intro⟩, step78347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40756 : Forces 14 118 11 [1,6,8,0,0,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40757 : Forces 14 118 11 [1,6,8,0,0,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21802 : Forces 14 118 10 [1,6,8,0,0,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40752⟩, step40753⟩, True.intro⟩, step40754⟩, step40755⟩, step40756⟩, True.intro⟩, step40757⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
