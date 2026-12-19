import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38604 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38605 : Forces 14 118 11 [1,6,10,0,0,4,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step73371 : Forces 14 118 12 [1,6,0,10,0,4,0,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73372 : Forces 14 118 12 [1,6,11,10,0,4,0,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step73373 : Forces 14 118 12 [1,6,0,10,11,4,0,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120530 : Forces 14 118 13 [1,6,0,10,0,4,11,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154365 : Forces 14 118 14 [1,6,12,10,0,4,11,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154366 : Forces 14 118 14 [1,6,12,10,13,4,11,0,8,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154367 : Forces 14 118 14 [1,6,12,10,0,4,11,13,8,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step154368 : Forces 14 118 14 [1,6,12,10,0,4,11,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120531 : Forces 14 118 13 [1,6,12,10,0,4,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154366⟩, True.intro⟩, True.intro⟩, step154367⟩, True.intro⟩, True.intro⟩, step154368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120532 : Forces 14 118 13 [1,6,0,10,12,4,11,0,8,9,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154369 : Forces 14 118 14 [1,6,0,10,0,4,11,12,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154370 : Forces 14 118 14 [1,6,13,10,0,4,11,12,8,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154371 : Forces 14 118 14 [1,6,0,10,13,4,11,12,8,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154372 : Forces 14 118 14 [1,6,0,10,0,4,11,12,8,9,13,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step120533 : Forces 14 118 13 [1,6,0,10,0,4,11,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154370⟩, True.intro⟩, step154371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120534 : Forces 14 118 13 [1,6,0,10,0,4,11,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73374 : Forces 14 118 12 [1,6,0,10,0,4,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120531⟩, True.intro⟩, step120532⟩, True.intro⟩, True.intro⟩, step120533⟩, True.intro⟩, True.intro⟩, step120534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120535 : Forces 14 118 13 [1,6,0,10,0,4,0,11,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120536 : Forces 14 118 13 [1,6,12,10,0,4,0,11,8,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120537 : Forces 14 118 13 [1,6,0,10,12,4,0,11,8,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154373 : Forces 14 118 14 [1,6,0,10,0,4,12,11,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154374 : Forces 14 118 14 [1,6,13,10,0,4,12,11,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step154375 : Forces 14 118 14 [1,6,0,10,13,4,12,11,8,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154376 : Forces 14 118 14 [1,6,0,10,0,4,12,11,8,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120538 : Forces 14 118 13 [1,6,0,10,0,4,12,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154374⟩, True.intro⟩, step154375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120539 : Forces 14 118 13 [1,6,0,10,0,4,0,11,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73375 : Forces 14 118 12 [1,6,0,10,0,4,0,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120536⟩, True.intro⟩, step120537⟩, True.intro⟩, step120538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73376 : Forces 14 118 12 [1,6,0,10,0,4,0,0,8,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38606 : Forces 14 118 11 [1,6,0,10,0,4,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step73371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73372⟩, True.intro⟩, step73373⟩, True.intro⟩, step73374⟩, step73375⟩, True.intro⟩, True.intro⟩, step73376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73377 : Forces 14 118 12 [1,6,0,0,10,4,0,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step73378 : Forces 14 118 12 [1,6,11,0,10,4,0,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step73379 : Forces 14 118 12 [1,6,0,11,10,4,0,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120540 : Forces 14 118 13 [1,6,0,0,10,4,11,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154377 : Forces 14 118 14 [1,6,12,0,10,4,11,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154378 : Forces 14 118 14 [1,6,12,13,10,4,11,0,8,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step154379 : Forces 14 118 14 [1,6,12,0,10,4,11,13,8,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step154380 : Forces 14 118 14 [1,6,12,0,10,4,11,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120541 : Forces 14 118 13 [1,6,12,0,10,4,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154379⟩, True.intro⟩, True.intro⟩, step154380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120542 : Forces 14 118 13 [1,6,0,12,10,4,11,0,8,9,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120543 : Forces 14 118 13 [1,6,0,0,10,4,11,12,8,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120544 : Forces 14 118 13 [1,6,0,0,10,4,11,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73380 : Forces 14 118 12 [1,6,0,0,10,4,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120541⟩, step120542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120543⟩, True.intro⟩, True.intro⟩, step120544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73381 : Forces 14 118 12 [1,6,0,0,10,4,0,11,8,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73382 : Forces 14 118 12 [1,6,0,0,10,4,0,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38607 : Forces 14 118 11 [1,6,0,0,10,4,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step73377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73378⟩, step73379⟩, True.intro⟩, True.intro⟩, step73380⟩, step73381⟩, True.intro⟩, True.intro⟩, step73382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73383 : Forces 14 118 12 [1,6,0,0,0,4,10,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step73384 : Forces 14 118 12 [1,6,11,0,0,4,10,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120545 : Forces 14 118 13 [1,6,0,11,0,4,10,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154381 : Forces 14 118 14 [1,6,12,11,0,4,10,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154382 : Forces 14 118 14 [1,6,12,11,13,4,10,0,8,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154383 : Forces 14 118 14 [1,6,12,11,0,4,10,13,8,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step154384 : Forces 14 118 14 [1,6,12,11,0,4,10,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120546 : Forces 14 118 13 [1,6,12,11,0,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154382⟩, True.intro⟩, True.intro⟩, step154383⟩, True.intro⟩, True.intro⟩, step154384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120547 : Forces 14 118 13 [1,6,0,11,12,4,10,0,8,9,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120548 : Forces 14 118 13 [1,6,0,11,0,4,10,12,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120549 : Forces 14 118 13 [1,6,0,11,0,4,10,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73385 : Forces 14 118 12 [1,6,0,11,0,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120546⟩, True.intro⟩, step120547⟩, True.intro⟩, True.intro⟩, step120548⟩, True.intro⟩, True.intro⟩, step120549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120550 : Forces 14 118 13 [1,6,0,0,11,4,10,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154385 : Forces 14 118 14 [1,6,12,0,11,4,10,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154386 : Forces 14 118 14 [1,6,12,13,11,4,10,0,8,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step184038 : Forces 14 118 17 [1,6,12,0,11,4,10,13,8,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184039 : Forces 14 118 17 [1,6,12,16,11,4,10,13,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step184040 : Forces 14 118 17 [1,6,12,0,11,4,10,13,8,9,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step179053 : Forces 14 118 16 [1,6,12,0,11,4,10,13,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step184038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170487 : Forces 14 118 15 [1,6,12,0,11,4,10,13,8,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179053
  decide +kernel

theorem step154387 : Forces 14 118 14 [1,6,12,0,11,4,10,13,8,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170487
  decide +kernel

theorem step154388 : Forces 14 118 14 [1,6,12,0,11,4,10,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120551 : Forces 14 118 13 [1,6,12,0,11,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154387⟩, True.intro⟩, True.intro⟩, step154388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120552 : Forces 14 118 13 [1,6,0,12,11,4,10,0,8,9,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step120553 : Forces 14 118 13 [1,6,0,0,11,4,10,12,8,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120554 : Forces 14 118 13 [1,6,0,0,11,4,10,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73386 : Forces 14 118 12 [1,6,0,0,11,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120551⟩, step120552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120553⟩, True.intro⟩, True.intro⟩, step120554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73387 : Forces 14 118 12 [1,6,0,0,0,4,10,11,8,9,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad24cf34518828c2),(833,p 0x6cd5a86ad244f2c418820c2),(278,p 0x1218c6)] ?_
  decide +kernel

theorem step73388 : Forces 14 118 12 [1,6,0,0,0,4,10,0,8,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38608 : Forces 14 118 11 [1,6,0,0,0,4,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step73383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73384⟩, step73385⟩, step73386⟩, True.intro⟩, True.intro⟩, step73387⟩, True.intro⟩, True.intro⟩, step73388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73389 : Forces 14 118 12 [1,6,0,0,0,4,0,10,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73390 : Forces 14 118 12 [1,6,11,0,0,4,0,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120555 : Forces 14 118 13 [1,6,0,11,0,4,0,10,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120556 : Forces 14 118 13 [1,6,12,11,0,4,0,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120557 : Forces 14 118 13 [1,6,0,11,12,4,0,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step154389 : Forces 14 118 14 [1,6,0,11,0,4,12,10,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154390 : Forces 14 118 14 [1,6,13,11,0,4,12,10,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step154391 : Forces 14 118 14 [1,6,0,11,13,4,12,10,8,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154392 : Forces 14 118 14 [1,6,0,11,0,4,12,10,8,9,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step120558 : Forces 14 118 13 [1,6,0,11,0,4,12,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step154389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154390⟩, True.intro⟩, step154391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120559 : Forces 14 118 13 [1,6,0,11,0,4,0,10,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73391 : Forces 14 118 12 [1,6,0,11,0,4,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120556⟩, True.intro⟩, step120557⟩, True.intro⟩, step120558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73392 : Forces 14 118 12 [1,6,0,0,11,4,0,10,8,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step120560 : Forces 14 118 13 [1,6,0,0,0,4,11,10,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step120561 : Forces 14 118 13 [1,6,12,0,0,4,11,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120562 : Forces 14 118 13 [1,6,0,12,0,4,11,10,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120563 : Forces 14 118 13 [1,6,0,0,12,4,11,10,8,9,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step120564 : Forces 14 118 13 [1,6,0,0,0,4,11,10,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73393 : Forces 14 118 12 [1,6,0,0,0,4,11,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step120560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120561⟩, step120562⟩, step120563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73394 : Forces 14 118 12 [1,6,0,0,0,4,0,10,8,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38609 : Forces 14 118 11 [1,6,0,0,0,4,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step73389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73390⟩, step73391⟩, step73392⟩, True.intro⟩, step73393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38610 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,9,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20743 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step38604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38605⟩, step38606⟩, step38607⟩, True.intro⟩, step38608⟩, step38609⟩, True.intro⟩, True.intro⟩, step38610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38611 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38612 : Forces 14 118 11 [1,6,10,0,0,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9255320e61e68841842082102),(769,p 0x14a5133c73986922106),(1539,p 0x14a5113c73986922106),(769,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step73395 : Forces 14 118 12 [1,6,0,10,0,4,0,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73396 : Forces 14 118 12 [1,6,11,10,0,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step73397 : Forces 14 118 12 [1,6,0,10,11,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step73398 : Forces 14 118 12 [1,6,0,10,0,4,11,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step154393 : Forces 14 118 14 [1,6,0,10,0,4,0,11,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154394 : Forces 14 118 14 [1,6,13,10,0,4,0,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step179054 : Forces 14 118 16 [1,6,0,10,13,4,0,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184041 : Forces 14 118 17 [1,6,15,10,13,4,0,11,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184042 : Forces 14 118 17 [1,6,15,10,13,4,16,11,8,0,9,3,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step184043 : Forces 14 118 17 [1,6,15,10,13,4,0,11,8,16,9,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step179055 : Forces 14 118 16 [1,6,15,10,13,4,0,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step184041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184042⟩, True.intro⟩, True.intro⟩, step184043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179056 : Forces 14 118 16 [1,6,0,10,13,4,15,11,8,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179057 : Forces 14 118 16 [1,6,0,10,13,4,0,11,8,15,9,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step170488 : Forces 14 118 15 [1,6,0,10,13,4,0,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179056⟩, True.intro⟩, True.intro⟩, step179057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154395 : Forces 14 118 14 [1,6,0,10,13,4,0,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170488
  decide +kernel

theorem step179058 : Forces 14 118 16 [1,6,0,10,0,4,13,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179059 : Forces 14 118 16 [1,6,15,10,0,4,13,11,8,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step179060 : Forces 14 118 16 [1,6,0,10,15,4,13,11,8,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179061 : Forces 14 118 16 [1,6,0,10,0,4,13,11,8,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step170489 : Forces 14 118 15 [1,6,0,10,0,4,13,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179059⟩, True.intro⟩, step179060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154396 : Forces 14 118 14 [1,6,0,10,0,4,13,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170489
  decide +kernel

theorem step154397 : Forces 14 118 14 [1,6,0,10,0,4,0,11,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step120565 : Forces 14 118 13 [1,6,0,10,0,4,0,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step154393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154394⟩, True.intro⟩, step154395⟩, True.intro⟩, step154396⟩, True.intro⟩, True.intro⟩, step154397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73399 : Forces 14 118 12 [1,6,0,10,0,4,0,11,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120565
  decide +kernel

theorem step73400 : Forces 14 118 12 [1,6,0,10,0,4,0,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38613 : Forces 14 118 11 [1,6,0,10,0,4,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step73395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73396⟩, True.intro⟩, step73397⟩, True.intro⟩, step73398⟩, step73399⟩, True.intro⟩, step73400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38614 : Forces 14 118 11 [1,6,0,0,10,4,0,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38615 : Forces 14 118 11 [1,6,0,0,0,4,10,0,8,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step73401 : Forces 14 118 12 [1,6,0,0,0,4,0,10,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73402 : Forces 14 118 12 [1,6,11,0,0,4,0,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step154398 : Forces 14 118 14 [1,6,0,11,0,4,0,10,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179062 : Forces 14 118 16 [1,6,13,11,0,4,0,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179063 : Forces 14 118 16 [1,6,13,11,15,4,0,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step179064 : Forces 14 118 16 [1,6,13,11,0,4,15,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179065 : Forces 14 118 16 [1,6,13,11,0,4,0,10,8,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step170490 : Forces 14 118 15 [1,6,13,11,0,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179063⟩, True.intro⟩, step179064⟩, True.intro⟩, True.intro⟩, step179065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154399 : Forces 14 118 14 [1,6,13,11,0,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170490
  decide +kernel

theorem step179066 : Forces 14 118 16 [1,6,0,11,13,4,0,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184044 : Forces 14 118 17 [1,6,15,11,13,4,0,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184045 : Forces 14 118 17 [1,6,15,11,13,4,16,10,8,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step184046 : Forces 14 118 17 [1,6,15,11,13,4,0,10,8,16,9,3,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step179067 : Forces 14 118 16 [1,6,15,11,13,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step184044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184045⟩, True.intro⟩, True.intro⟩, step184046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179068 : Forces 14 118 16 [1,6,0,11,13,4,15,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179069 : Forces 14 118 16 [1,6,0,11,13,4,0,10,8,15,9,3,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step170491 : Forces 14 118 15 [1,6,0,11,13,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179068⟩, True.intro⟩, True.intro⟩, step179069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154400 : Forces 14 118 14 [1,6,0,11,13,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170491
  decide +kernel

theorem step179070 : Forces 14 118 16 [1,6,0,11,0,4,13,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step184047 : Forces 14 118 17 [1,6,15,11,0,4,13,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a3911ca40c51852882942),(2,p 0x36529229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step184048 : Forces 14 118 17 [1,6,15,11,16,4,13,10,8,0,9,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step184049 : Forces 14 118 17 [1,6,15,11,0,4,13,10,8,16,9,3,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step179071 : Forces 14 118 16 [1,6,15,11,0,4,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step184047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179072 : Forces 14 118 16 [1,6,0,11,15,4,13,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179073 : Forces 14 118 16 [1,6,0,11,0,4,13,10,8,15,9,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step170492 : Forces 14 118 15 [1,6,0,11,0,4,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179071⟩, True.intro⟩, step179072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154401 : Forces 14 118 14 [1,6,0,11,0,4,13,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170492
  decide +kernel

theorem step154402 : Forces 14 118 14 [1,6,0,11,0,4,0,10,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step120566 : Forces 14 118 13 [1,6,0,11,0,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step154398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154399⟩, True.intro⟩, step154400⟩, True.intro⟩, step154401⟩, True.intro⟩, True.intro⟩, step154402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73403 : Forces 14 118 12 [1,6,0,11,0,4,0,10,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120566
  decide +kernel

theorem step73404 : Forces 14 118 12 [1,6,0,0,11,4,0,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step73405 : Forces 14 118 12 [1,6,0,0,0,4,11,10,8,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524529044f24418820c2),(1364,p 0x52943491c318818c2),(454,p 0xa52869218c6)] ?_
  decide +kernel

theorem step73406 : Forces 14 118 12 [1,6,0,0,0,4,0,10,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38616 : Forces 14 118 11 [1,6,0,0,0,4,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step73401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73402⟩, step73403⟩, step73404⟩, True.intro⟩, step73405⟩, True.intro⟩, True.intro⟩, step73406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38617 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20744 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step38611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38612⟩, step38613⟩, step38614⟩, True.intro⟩, step38615⟩, step38616⟩, True.intro⟩, step38617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20745 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
