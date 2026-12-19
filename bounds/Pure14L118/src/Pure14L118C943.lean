import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40800 : Forces 14 118 11 [1,6,0,0,8,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step40801 : Forces 14 118 11 [1,6,10,0,8,9,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step40802 : Forces 14 118 11 [1,6,0,10,8,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step78438 : Forces 14 118 12 [1,6,0,0,8,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78439 : Forces 14 118 12 [1,6,11,0,8,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78440 : Forces 14 118 12 [1,6,0,11,8,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126507 : Forces 14 118 13 [1,6,0,0,8,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126508 : Forces 14 118 13 [1,6,12,0,8,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157627 : Forces 14 118 14 [1,6,0,12,8,9,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157628 : Forces 14 118 14 [1,6,13,12,8,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157629 : Forces 14 118 14 [1,6,0,12,8,9,10,11,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157630 : Forces 14 118 14 [1,6,0,12,8,9,10,11,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step126509 : Forces 14 118 13 [1,6,0,12,8,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157629⟩, True.intro⟩, step157630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126510 : Forces 14 118 13 [1,6,0,0,8,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126511 : Forces 14 118 13 [1,6,0,0,8,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78441 : Forces 14 118 12 [1,6,0,0,8,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126508⟩, step126509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126510⟩, True.intro⟩, step126511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126512 : Forces 14 118 13 [1,6,0,0,8,9,10,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126513 : Forces 14 118 13 [1,6,12,0,8,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126514 : Forces 14 118 13 [1,6,0,12,8,9,10,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126515 : Forces 14 118 13 [1,6,0,0,8,9,10,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126516 : Forces 14 118 13 [1,6,0,0,8,9,10,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78442 : Forces 14 118 12 [1,6,0,0,8,9,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126513⟩, step126514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126515⟩, True.intro⟩, True.intro⟩, step126516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78443 : Forces 14 118 12 [1,6,0,0,8,9,10,0,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step40803 : Forces 14 118 11 [1,6,0,0,8,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78439⟩, step78440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78441⟩, step78442⟩, True.intro⟩, step78443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78444 : Forces 14 118 12 [1,6,0,0,8,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step78445 : Forces 14 118 12 [1,6,11,0,8,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step126517 : Forces 14 118 13 [1,6,0,11,8,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126518 : Forces 14 118 13 [1,6,12,11,8,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157631 : Forces 14 118 14 [1,6,0,11,8,9,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157632 : Forces 14 118 14 [1,6,13,11,8,9,12,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step157633 : Forces 14 118 14 [1,6,0,11,8,9,12,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157634 : Forces 14 118 14 [1,6,0,11,8,9,12,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126519 : Forces 14 118 13 [1,6,0,11,8,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157633⟩, True.intro⟩, step157634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126520 : Forces 14 118 13 [1,6,0,11,8,9,0,10,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126521 : Forces 14 118 13 [1,6,0,11,8,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78446 : Forces 14 118 12 [1,6,0,11,8,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126519⟩, True.intro⟩, step126520⟩, True.intro⟩, step126521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126522 : Forces 14 118 13 [1,6,0,0,8,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step157635 : Forces 14 118 14 [1,6,12,0,8,9,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157636 : Forces 14 118 14 [1,6,12,13,8,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157637 : Forces 14 118 14 [1,6,12,0,8,9,11,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157638 : Forces 14 118 14 [1,6,12,0,8,9,11,10,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step126523 : Forces 14 118 13 [1,6,12,0,8,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157637⟩, True.intro⟩, step157638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126524 : Forces 14 118 13 [1,6,0,12,8,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step126525 : Forces 14 118 13 [1,6,0,0,8,9,11,10,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step126526 : Forces 14 118 13 [1,6,0,0,8,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78447 : Forces 14 118 12 [1,6,0,0,8,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126523⟩, step126524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126525⟩, True.intro⟩, step126526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78448 : Forces 14 118 12 [1,6,0,0,8,9,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78449 : Forces 14 118 12 [1,6,0,0,8,9,0,10,0,4,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40804 : Forces 14 118 11 [1,6,0,0,8,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78445⟩, step78446⟩, True.intro⟩, True.intro⟩, step78447⟩, True.intro⟩, step78448⟩, True.intro⟩, step78449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78450 : Forces 14 118 12 [1,6,0,0,8,9,0,0,10,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step78451 : Forces 14 118 12 [1,6,11,0,8,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78452 : Forces 14 118 12 [1,6,0,11,8,9,0,0,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step126527 : Forces 14 118 13 [1,6,0,0,8,9,11,0,10,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step157639 : Forces 14 118 14 [1,6,12,0,8,9,11,0,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157640 : Forces 14 118 14 [1,6,12,13,8,9,11,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step157641 : Forces 14 118 14 [1,6,12,0,8,9,11,13,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step157642 : Forces 14 118 14 [1,6,12,0,8,9,11,0,10,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step126528 : Forces 14 118 13 [1,6,12,0,8,9,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157641⟩, True.intro⟩, True.intro⟩, step157642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126529 : Forces 14 118 13 [1,6,0,12,8,9,11,0,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step126530 : Forces 14 118 13 [1,6,0,0,8,9,11,12,10,4,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step126531 : Forces 14 118 13 [1,6,0,0,8,9,11,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78453 : Forces 14 118 12 [1,6,0,0,8,9,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step126527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126528⟩, step126529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126530⟩, True.intro⟩, True.intro⟩, step126531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78454 : Forces 14 118 12 [1,6,0,0,8,9,0,11,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78455 : Forces 14 118 12 [1,6,0,0,8,9,0,0,10,4,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40805 : Forces 14 118 11 [1,6,0,0,8,9,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step78450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78451⟩, step78452⟩, True.intro⟩, True.intro⟩, step78453⟩, step78454⟩, True.intro⟩, True.intro⟩, step78455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40806 : Forces 14 118 11 [1,6,0,0,8,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step21818 : Forces 14 118 10 [1,6,0,0,8,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40801⟩, step40802⟩, True.intro⟩, True.intro⟩, step40803⟩, step40804⟩, step40805⟩, True.intro⟩, step40806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40807 : Forces 14 118 11 [1,6,0,0,8,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step78456 : Forces 14 118 12 [1,6,10,0,8,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78457 : Forces 14 118 12 [1,6,10,11,8,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46d929072a418a1cc40c61863083182),(1,p 0xd9ab51b5ca41ca9062873103186),(3,p 0xd9ab51b5ca41c99062873103186),(1,p 0xd9ab51b54a41c99062873103186),(1,p 0x6cd5a8daa520e4483143188),(1,p 0x6cd5a8baa520e4483143188),(4,p 0x366ad4555210722398a),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step126532 : Forces 14 118 13 [1,6,10,0,8,11,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126533 : Forces 14 118 13 [1,6,10,12,8,11,9,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step157643 : Forces 14 118 14 [1,6,10,0,8,11,9,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157644 : Forces 14 118 14 [1,6,10,13,8,11,9,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157645 : Forces 14 118 14 [1,6,10,0,8,11,9,12,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157646 : Forces 14 118 14 [1,6,10,0,8,11,9,12,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126534 : Forces 14 118 13 [1,6,10,0,8,11,9,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157645⟩, True.intro⟩, step157646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126535 : Forces 14 118 13 [1,6,10,0,8,11,9,0,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126536 : Forces 14 118 13 [1,6,10,0,8,11,9,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78458 : Forces 14 118 12 [1,6,10,0,8,11,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126534⟩, step126535⟩, True.intro⟩, step126536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126537 : Forces 14 118 13 [1,6,10,0,8,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126538 : Forces 14 118 13 [1,6,10,12,8,0,9,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126539 : Forces 14 118 13 [1,6,10,0,8,12,9,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126540 : Forces 14 118 13 [1,6,10,0,8,0,9,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126541 : Forces 14 118 13 [1,6,10,0,8,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78459 : Forces 14 118 12 [1,6,10,0,8,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126538⟩, True.intro⟩, step126539⟩, True.intro⟩, True.intro⟩, step126540⟩, True.intro⟩, step126541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126542 : Forces 14 118 13 [1,6,10,0,8,0,9,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step126543 : Forces 14 118 13 [1,6,10,12,8,0,9,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step157647 : Forces 14 118 14 [1,6,10,0,8,12,9,0,11,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157648 : Forces 14 118 14 [1,6,10,13,8,12,9,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172310 : Forces 14 118 15 [1,6,10,0,8,12,9,13,11,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172311 : Forces 14 118 15 [1,6,10,14,8,12,9,13,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step172312 : Forces 14 118 15 [1,6,10,0,8,12,9,13,11,4,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157649 : Forces 14 118 14 [1,6,10,0,8,12,9,13,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step172310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157650 : Forces 14 118 14 [1,6,10,0,8,12,9,0,11,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126544 : Forces 14 118 13 [1,6,10,0,8,12,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step157647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157649⟩, True.intro⟩, True.intro⟩, step157650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126545 : Forces 14 118 13 [1,6,10,0,8,0,9,12,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step126546 : Forces 14 118 13 [1,6,10,0,8,0,9,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78460 : Forces 14 118 12 [1,6,10,0,8,0,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126543⟩, True.intro⟩, step126544⟩, True.intro⟩, step126545⟩, True.intro⟩, True.intro⟩, step126546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78461 : Forces 14 118 12 [1,6,10,0,8,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40808 : Forces 14 118 11 [1,6,10,0,8,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78457⟩, True.intro⟩, step78458⟩, True.intro⟩, step78459⟩, step78460⟩, True.intro⟩, step78461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40809 : Forces 14 118 11 [1,6,0,10,8,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step78462 : Forces 14 118 12 [1,6,0,0,8,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78463 : Forces 14 118 12 [1,6,11,0,8,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step78464 : Forces 14 118 12 [1,6,0,11,8,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126547 : Forces 14 118 13 [1,6,0,0,8,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126548 : Forces 14 118 13 [1,6,12,0,8,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126549 : Forces 14 118 13 [1,6,0,12,8,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126550 : Forces 14 118 13 [1,6,0,0,8,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126551 : Forces 14 118 13 [1,6,0,0,8,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78465 : Forces 14 118 12 [1,6,0,0,8,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126548⟩, step126549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126550⟩, True.intro⟩, step126551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126552 : Forces 14 118 13 [1,6,0,0,8,10,9,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126553 : Forces 14 118 13 [1,6,12,0,8,10,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126554 : Forces 14 118 13 [1,6,0,12,8,10,9,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126555 : Forces 14 118 13 [1,6,0,0,8,10,9,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126556 : Forces 14 118 13 [1,6,0,0,8,10,9,0,11,4,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step78466 : Forces 14 118 12 [1,6,0,0,8,10,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126553⟩, step126554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126555⟩, True.intro⟩, True.intro⟩, step126556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78467 : Forces 14 118 12 [1,6,0,0,8,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step40810 : Forces 14 118 11 [1,6,0,0,8,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78463⟩, step78464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78465⟩, step78466⟩, True.intro⟩, step78467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78468 : Forces 14 118 12 [1,6,0,0,8,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step126557 : Forces 14 118 13 [1,6,11,0,8,0,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126558 : Forces 14 118 13 [1,6,11,12,8,0,9,10,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c99062873103186),(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step157651 : Forces 14 118 14 [1,6,11,0,8,12,9,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157652 : Forces 14 118 14 [1,6,11,13,8,12,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step157653 : Forces 14 118 14 [1,6,11,0,8,12,9,10,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157654 : Forces 14 118 14 [1,6,11,0,8,12,9,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126559 : Forces 14 118 13 [1,6,11,0,8,12,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157653⟩, True.intro⟩, step157654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157655 : Forces 14 118 14 [1,6,11,0,8,0,9,10,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step157656 : Forces 14 118 14 [1,6,11,13,8,0,9,10,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step157657 : Forces 14 118 14 [1,6,11,0,8,13,9,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step157658 : Forces 14 118 14 [1,6,11,0,8,0,9,10,12,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126560 : Forces 14 118 13 [1,6,11,0,8,0,9,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157656⟩, True.intro⟩, step157657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126561 : Forces 14 118 13 [1,6,11,0,8,0,9,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78469 : Forces 14 118 12 [1,6,11,0,8,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126558⟩, True.intro⟩, step126559⟩, True.intro⟩, True.intro⟩, step126560⟩, True.intro⟩, step126561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78470 : Forces 14 118 12 [1,6,0,11,8,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step78471 : Forces 14 118 12 [1,6,0,0,8,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78472 : Forces 14 118 12 [1,6,0,0,8,0,9,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78473 : Forces 14 118 12 [1,6,0,0,8,0,9,10,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step40811 : Forces 14 118 11 [1,6,0,0,8,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78469⟩, step78470⟩, True.intro⟩, step78471⟩, True.intro⟩, True.intro⟩, step78472⟩, True.intro⟩, step78473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40812 : Forces 14 118 11 [1,6,0,0,8,0,9,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step40813 : Forces 14 118 11 [1,6,0,0,8,0,9,0,0,4,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21819 : Forces 14 118 10 [1,6,0,0,8,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40808⟩, step40809⟩, True.intro⟩, step40810⟩, True.intro⟩, step40811⟩, step40812⟩, True.intro⟩, step40813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40814 : Forces 14 118 11 [1,6,0,0,8,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step78474 : Forces 14 118 12 [1,6,10,0,8,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78475 : Forces 14 118 12 [1,6,10,11,8,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46cc4a0aaa418a1cc40c61863083182),(1,p 0xd9ab51b2d282aa9062873103186),(3,p 0xd9ab51b2d282a99062873103186),(1,p 0xd9ab51b29282a99062873103186),(1,p 0x6cd5a8d9494154483143188),(1,p 0x6cd5a8b9494154483143188),(4,p 0x366ad454a4a08a2398a),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step126562 : Forces 14 118 13 [1,6,10,0,8,11,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126563 : Forces 14 118 13 [1,6,10,12,8,11,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step157659 : Forces 14 118 14 [1,6,10,0,8,11,12,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157660 : Forces 14 118 14 [1,6,10,13,8,11,12,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157661 : Forces 14 118 14 [1,6,10,0,8,11,12,9,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157662 : Forces 14 118 14 [1,6,10,0,8,11,12,9,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126564 : Forces 14 118 13 [1,6,10,0,8,11,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157661⟩, True.intro⟩, step157662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126565 : Forces 14 118 13 [1,6,10,0,8,11,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126566 : Forces 14 118 13 [1,6,10,0,8,11,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78476 : Forces 14 118 12 [1,6,10,0,8,11,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126563⟩, True.intro⟩, True.intro⟩, step126564⟩, True.intro⟩, step126565⟩, True.intro⟩, step126566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126567 : Forces 14 118 13 [1,6,10,0,8,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126568 : Forces 14 118 13 [1,6,10,12,8,0,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126569 : Forces 14 118 13 [1,6,10,0,8,12,11,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126570 : Forces 14 118 13 [1,6,10,0,8,0,11,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126571 : Forces 14 118 13 [1,6,10,0,8,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78477 : Forces 14 118 12 [1,6,10,0,8,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126568⟩, True.intro⟩, step126569⟩, True.intro⟩, True.intro⟩, step126570⟩, True.intro⟩, step126571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78478 : Forces 14 118 12 [1,6,10,0,8,0,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step78479 : Forces 14 118 12 [1,6,10,0,8,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40815 : Forces 14 118 11 [1,6,10,0,8,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78475⟩, True.intro⟩, step78476⟩, step78477⟩, True.intro⟩, step78478⟩, True.intro⟩, step78479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40816 : Forces 14 118 11 [1,6,0,10,8,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step78480 : Forces 14 118 12 [1,6,0,0,8,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step78481 : Forces 14 118 12 [1,6,11,0,8,10,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126572 : Forces 14 118 13 [1,6,0,11,8,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126573 : Forces 14 118 13 [1,6,12,11,8,10,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step157663 : Forces 14 118 14 [1,6,0,11,8,10,12,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157664 : Forces 14 118 14 [1,6,13,11,8,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step157665 : Forces 14 118 14 [1,6,0,11,8,10,12,9,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step157666 : Forces 14 118 14 [1,6,0,11,8,10,12,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126574 : Forces 14 118 13 [1,6,0,11,8,10,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157665⟩, True.intro⟩, step157666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126575 : Forces 14 118 13 [1,6,0,11,8,10,0,9,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126576 : Forces 14 118 13 [1,6,0,11,8,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step78482 : Forces 14 118 12 [1,6,0,11,8,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126574⟩, True.intro⟩, step126575⟩, True.intro⟩, step126576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126577 : Forces 14 118 13 [1,6,0,0,8,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126578 : Forces 14 118 13 [1,6,12,0,8,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126579 : Forces 14 118 13 [1,6,0,12,8,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126580 : Forces 14 118 13 [1,6,0,0,8,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step126581 : Forces 14 118 13 [1,6,0,0,8,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78483 : Forces 14 118 12 [1,6,0,0,8,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126578⟩, step126579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126580⟩, True.intro⟩, step126581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78484 : Forces 14 118 12 [1,6,0,0,8,10,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step78485 : Forces 14 118 12 [1,6,0,0,8,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step40817 : Forces 14 118 11 [1,6,0,0,8,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78481⟩, step78482⟩, True.intro⟩, True.intro⟩, step78483⟩, True.intro⟩, step78484⟩, True.intro⟩, step78485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78486 : Forces 14 118 12 [1,6,0,0,8,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step126582 : Forces 14 118 13 [1,6,11,0,8,0,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126583 : Forces 14 118 13 [1,6,11,12,8,0,10,9,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c99062873103186),(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step157667 : Forces 14 118 14 [1,6,11,0,8,12,10,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157668 : Forces 14 118 14 [1,6,11,13,8,12,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step157669 : Forces 14 118 14 [1,6,11,0,8,12,10,9,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157670 : Forces 14 118 14 [1,6,11,0,8,12,10,9,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126584 : Forces 14 118 13 [1,6,11,0,8,12,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157669⟩, True.intro⟩, step157670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157671 : Forces 14 118 14 [1,6,11,0,8,0,10,9,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step157672 : Forces 14 118 14 [1,6,11,13,8,0,10,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step157673 : Forces 14 118 14 [1,6,11,0,8,13,10,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157674 : Forces 14 118 14 [1,6,11,0,8,0,10,9,12,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126585 : Forces 14 118 13 [1,6,11,0,8,0,10,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step157671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157672⟩, True.intro⟩, step157673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126586 : Forces 14 118 13 [1,6,11,0,8,0,10,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78487 : Forces 14 118 12 [1,6,11,0,8,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126583⟩, True.intro⟩, step126584⟩, True.intro⟩, True.intro⟩, step126585⟩, True.intro⟩, step126586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78488 : Forces 14 118 12 [1,6,0,11,8,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step78489 : Forces 14 118 12 [1,6,0,0,8,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78490 : Forces 14 118 12 [1,6,0,0,8,0,10,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78491 : Forces 14 118 12 [1,6,0,0,8,0,10,9,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step40818 : Forces 14 118 11 [1,6,0,0,8,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78487⟩, step78488⟩, True.intro⟩, step78489⟩, True.intro⟩, True.intro⟩, step78490⟩, True.intro⟩, step78491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40819 : Forces 14 118 11 [1,6,0,0,8,0,0,9,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40820 : Forces 14 118 11 [1,6,0,0,8,0,0,9,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21820 : Forces 14 118 10 [1,6,0,0,8,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40815⟩, step40816⟩, True.intro⟩, step40817⟩, step40818⟩, True.intro⟩, step40819⟩, True.intro⟩, step40820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21821 : Forces 14 118 10 [1,6,0,0,8,0,0,0,9,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xd9ab50d5a4baa990628f34518828c2),(172,p 0xd9ab50d5a4aaa88e628d2c418820c2),(345,p 0x113c631818c6)] ?_
  decide +kernel

theorem step21822 : Forces 14 118 10 [1,6,0,0,8,0,0,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21823 : Forces 14 118 10 [1,6,0,0,0,8,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
