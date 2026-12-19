import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32211 : Forces 14 118 11 [1,3,0,0,0,6,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step60126 : Forces 14 118 12 [1,3,10,0,0,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step103550 : Forces 14 118 13 [1,3,10,11,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step103551 : Forces 14 118 13 [1,3,10,11,12,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step103552 : Forces 14 118 13 [1,3,10,11,0,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103553 : Forces 14 118 13 [1,3,10,11,0,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103554 : Forces 14 118 13 [1,3,10,11,0,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step60127 : Forces 14 118 12 [1,3,10,11,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103551⟩, True.intro⟩, step103552⟩, True.intro⟩, step103553⟩, True.intro⟩, step103554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103555 : Forces 14 118 13 [1,3,10,0,11,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step103556 : Forces 14 118 13 [1,3,10,12,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176428 : Forces 14 118 16 [1,3,10,0,11,6,12,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176429 : Forces 14 118 16 [1,3,10,15,11,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step182400 : Forces 14 118 17 [1,3,10,0,11,6,12,9,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182401 : Forces 14 118 17 [1,3,10,16,11,6,12,9,15,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step182402 : Forces 14 118 17 [1,3,10,0,11,6,12,9,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176430 : Forces 14 118 16 [1,3,10,0,11,6,12,9,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182403 : Forces 14 118 17 [1,3,10,0,11,6,12,9,0,8,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step182404 : Forces 14 118 17 [1,3,10,16,11,6,12,9,0,8,15,5,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step186797 : Forces 14 118 20 [1,3,10,0,11,6,12,9,16,8,15,5,2] [19] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186798 : Forces 14 118 20 [1,3,10,19,11,6,12,9,16,8,15,5,2] [] Required := by
  refine collision 3 5 9 13 30 ?_
  decide +kernel

theorem step186561 : Forces 14 118 19 [1,3,10,0,11,6,12,9,16,8,15,5,2] [] Required := by
  refine splitGap ?_ step186797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185501 : Forces 14 118 18 [1,3,10,0,11,6,12,9,16,8,15,5,2] [] Required := by
  refine advance 5 7 ?_ step186561
  decide +kernel

theorem step182405 : Forces 14 118 17 [1,3,10,0,11,6,12,9,16,8,15,5,2] [] Required := by
  refine advance 4 6 ?_ step185501
  decide +kernel

theorem step176431 : Forces 14 118 16 [1,3,10,0,11,6,12,9,0,8,15,5,2] [] Required := by
  refine splitGap ?_ step182403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166058 : Forces 14 118 15 [1,3,10,0,11,6,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176430⟩, True.intro⟩, step176431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143735 : Forces 14 118 14 [1,3,10,0,11,6,12,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166058
  decide +kernel

theorem step103557 : Forces 14 118 13 [1,3,10,0,11,6,12,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143735
  decide +kernel

theorem step176432 : Forces 14 118 16 [1,3,10,0,11,6,0,9,12,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176433 : Forces 14 118 16 [1,3,10,15,11,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176434 : Forces 14 118 16 [1,3,10,0,11,6,15,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176435 : Forces 14 118 16 [1,3,10,0,11,6,0,9,12,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166059 : Forces 14 118 15 [1,3,10,0,11,6,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step176432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176433⟩, True.intro⟩, True.intro⟩, step176434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143736 : Forces 14 118 14 [1,3,10,0,11,6,0,9,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166059
  decide +kernel

theorem step103558 : Forces 14 118 13 [1,3,10,0,11,6,0,9,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143736
  decide +kernel

theorem step103559 : Forces 14 118 13 [1,3,10,0,11,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60128 : Forces 14 118 12 [1,3,10,0,11,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103556⟩, True.intro⟩, True.intro⟩, step103557⟩, True.intro⟩, step103558⟩, True.intro⟩, step103559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103560 : Forces 14 118 13 [1,3,10,0,0,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step103561 : Forces 14 118 13 [1,3,10,12,0,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step176436 : Forces 14 118 16 [1,3,10,0,12,6,11,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176437 : Forces 14 118 16 [1,3,10,15,12,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step182406 : Forces 14 118 17 [1,3,10,0,12,6,11,9,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182407 : Forces 14 118 17 [1,3,10,16,12,6,11,9,15,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step182408 : Forces 14 118 17 [1,3,10,0,12,6,11,9,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176438 : Forces 14 118 16 [1,3,10,0,12,6,11,9,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176439 : Forces 14 118 16 [1,3,10,0,12,6,11,9,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166060 : Forces 14 118 15 [1,3,10,0,12,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176438⟩, True.intro⟩, step176439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143737 : Forces 14 118 14 [1,3,10,0,12,6,11,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166060
  decide +kernel

theorem step103562 : Forces 14 118 13 [1,3,10,0,12,6,11,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143737
  decide +kernel

theorem step103563 : Forces 14 118 13 [1,3,10,0,0,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103564 : Forces 14 118 13 [1,3,10,0,0,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60129 : Forces 14 118 12 [1,3,10,0,0,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103561⟩, step103562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103563⟩, True.intro⟩, step103564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103565 : Forces 14 118 13 [1,3,10,0,0,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176440 : Forces 14 118 16 [1,3,10,12,0,6,0,9,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182409 : Forces 14 118 17 [1,3,10,12,15,6,0,9,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182410 : Forces 14 118 17 [1,3,10,12,15,6,16,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step182411 : Forces 14 118 17 [1,3,10,12,15,6,0,9,11,8,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176441 : Forces 14 118 16 [1,3,10,12,15,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182412 : Forces 14 118 17 [1,3,10,12,0,6,15,9,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182413 : Forces 14 118 17 [1,3,10,12,16,6,15,9,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182414 : Forces 14 118 17 [1,3,10,12,0,6,15,9,11,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176442 : Forces 14 118 16 [1,3,10,12,0,6,15,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176443 : Forces 14 118 16 [1,3,10,12,0,6,0,9,11,8,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step166061 : Forces 14 118 15 [1,3,10,12,0,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176441⟩, True.intro⟩, step176442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143738 : Forces 14 118 14 [1,3,10,12,0,6,0,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166061
  decide +kernel

theorem step103566 : Forces 14 118 13 [1,3,10,12,0,6,0,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143738
  decide +kernel

theorem step176444 : Forces 14 118 16 [1,3,10,0,12,6,0,9,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176445 : Forces 14 118 16 [1,3,10,15,12,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182415 : Forces 14 118 17 [1,3,10,0,12,6,15,9,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182416 : Forces 14 118 17 [1,3,10,16,12,6,15,9,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182417 : Forces 14 118 17 [1,3,10,0,12,6,15,9,11,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176446 : Forces 14 118 16 [1,3,10,0,12,6,15,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176447 : Forces 14 118 16 [1,3,10,0,12,6,0,9,11,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166062 : Forces 14 118 15 [1,3,10,0,12,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176445⟩, True.intro⟩, True.intro⟩, step176446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143739 : Forces 14 118 14 [1,3,10,0,12,6,0,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166062
  decide +kernel

theorem step103567 : Forces 14 118 13 [1,3,10,0,12,6,0,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143739
  decide +kernel

theorem step176448 : Forces 14 118 16 [1,3,10,0,0,6,12,9,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176449 : Forces 14 118 16 [1,3,10,15,0,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step176450 : Forces 14 118 16 [1,3,10,0,15,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176451 : Forces 14 118 16 [1,3,10,0,0,6,12,9,11,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166063 : Forces 14 118 15 [1,3,10,0,0,6,12,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176449⟩, step176450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143740 : Forces 14 118 14 [1,3,10,0,0,6,12,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166063
  decide +kernel

theorem step103568 : Forces 14 118 13 [1,3,10,0,0,6,12,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143740
  decide +kernel

theorem step103569 : Forces 14 118 13 [1,3,10,0,0,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60130 : Forces 14 118 12 [1,3,10,0,0,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103566⟩, step103567⟩, True.intro⟩, step103568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60131 : Forces 14 118 12 [1,3,10,0,0,6,0,9,0,8,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32212 : Forces 14 118 11 [1,3,10,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60127⟩, step60128⟩, True.intro⟩, step60129⟩, True.intro⟩, step60130⟩, True.intro⟩, step60131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60132 : Forces 14 118 12 [1,3,0,10,0,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103570 : Forces 14 118 13 [1,3,11,10,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step103571 : Forces 14 118 13 [1,3,11,10,12,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step103572 : Forces 14 118 13 [1,3,11,10,0,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103573 : Forces 14 118 13 [1,3,11,10,0,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103574 : Forces 14 118 13 [1,3,11,10,0,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step60133 : Forces 14 118 12 [1,3,11,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103571⟩, True.intro⟩, step103572⟩, True.intro⟩, step103573⟩, True.intro⟩, step103574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103575 : Forces 14 118 13 [1,3,0,10,11,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103576 : Forces 14 118 13 [1,3,12,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step103577 : Forces 14 118 13 [1,3,0,10,11,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step103578 : Forces 14 118 13 [1,3,0,10,11,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103579 : Forces 14 118 13 [1,3,0,10,11,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60134 : Forces 14 118 12 [1,3,0,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103577⟩, True.intro⟩, step103578⟩, True.intro⟩, step103579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103580 : Forces 14 118 13 [1,3,0,10,0,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103581 : Forces 14 118 13 [1,3,12,10,0,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step143741 : Forces 14 118 14 [1,3,0,10,12,6,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143742 : Forces 14 118 14 [1,3,13,10,12,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step143743 : Forces 14 118 14 [1,3,0,10,12,6,11,9,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step143744 : Forces 14 118 14 [1,3,0,10,12,6,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103582 : Forces 14 118 13 [1,3,0,10,12,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143743⟩, True.intro⟩, step143744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103583 : Forces 14 118 13 [1,3,0,10,0,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103584 : Forces 14 118 13 [1,3,0,10,0,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60135 : Forces 14 118 12 [1,3,0,10,0,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103581⟩, True.intro⟩, step103582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103583⟩, True.intro⟩, step103584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103585 : Forces 14 118 13 [1,3,0,10,0,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143745 : Forces 14 118 14 [1,3,12,10,0,6,0,9,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143746 : Forces 14 118 14 [1,3,12,10,13,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143747 : Forces 14 118 14 [1,3,12,10,0,6,13,9,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step143748 : Forces 14 118 14 [1,3,12,10,0,6,0,9,11,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103586 : Forces 14 118 13 [1,3,12,10,0,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143746⟩, True.intro⟩, step143747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103587 : Forces 14 118 13 [1,3,0,10,12,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step143749 : Forces 14 118 14 [1,3,0,10,0,6,12,9,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143750 : Forces 14 118 14 [1,3,13,10,0,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step143751 : Forces 14 118 14 [1,3,0,10,13,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143752 : Forces 14 118 14 [1,3,0,10,0,6,12,9,11,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103588 : Forces 14 118 13 [1,3,0,10,0,6,12,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143750⟩, True.intro⟩, step143751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103589 : Forces 14 118 13 [1,3,0,10,0,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60136 : Forces 14 118 12 [1,3,0,10,0,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103586⟩, True.intro⟩, step103587⟩, True.intro⟩, step103588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103590 : Forces 14 118 13 [1,3,0,10,0,6,0,9,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103591 : Forces 14 118 13 [1,3,12,10,0,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103592 : Forces 14 118 13 [1,3,0,10,12,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step103593 : Forces 14 118 13 [1,3,0,10,0,6,12,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103594 : Forces 14 118 13 [1,3,0,10,0,6,0,9,12,8,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step60137 : Forces 14 118 12 [1,3,0,10,0,6,0,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step103590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103591⟩, True.intro⟩, step103592⟩, True.intro⟩, step103593⟩, True.intro⟩, step103594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32213 : Forces 14 118 11 [1,3,0,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60133⟩, True.intro⟩, step60134⟩, True.intro⟩, step60135⟩, True.intro⟩, step60136⟩, True.intro⟩, step60137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60138 : Forces 14 118 12 [1,3,0,0,10,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step103595 : Forces 14 118 13 [1,3,11,0,10,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step103596 : Forces 14 118 13 [1,3,11,12,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143753 : Forces 14 118 14 [1,3,11,0,10,6,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step143754 : Forces 14 118 14 [1,3,11,13,10,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step143755 : Forces 14 118 14 [1,3,11,0,10,6,12,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step143756 : Forces 14 118 14 [1,3,11,0,10,6,12,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103597 : Forces 14 118 13 [1,3,11,0,10,6,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143755⟩, True.intro⟩, step143756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143757 : Forces 14 118 14 [1,3,11,0,10,6,0,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143758 : Forces 14 118 14 [1,3,11,13,10,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143759 : Forces 14 118 14 [1,3,11,0,10,6,13,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143760 : Forces 14 118 14 [1,3,11,0,10,6,0,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103598 : Forces 14 118 13 [1,3,11,0,10,6,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143758⟩, True.intro⟩, True.intro⟩, step143759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103599 : Forces 14 118 13 [1,3,11,0,10,6,0,9,0,8,12,5,2] [] Required := by
  refine priced 20 [(3,p 0x5ca4a0890730739468841842082102),(1,p 0x2a4a504473982108),(1,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step60139 : Forces 14 118 12 [1,3,11,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103596⟩, True.intro⟩, True.intro⟩, step103597⟩, True.intro⟩, step103598⟩, True.intro⟩, step103599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103600 : Forces 14 118 13 [1,3,0,11,10,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103601 : Forces 14 118 13 [1,3,12,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103602 : Forces 14 118 13 [1,3,0,11,10,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step103603 : Forces 14 118 13 [1,3,0,11,10,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103604 : Forces 14 118 13 [1,3,0,11,10,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60140 : Forces 14 118 12 [1,3,0,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103602⟩, True.intro⟩, step103603⟩, True.intro⟩, step103604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103605 : Forces 14 118 13 [1,3,0,0,10,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103606 : Forces 14 118 13 [1,3,12,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143761 : Forces 14 118 14 [1,3,0,12,10,6,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143762 : Forces 14 118 14 [1,3,13,12,10,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143763 : Forces 14 118 14 [1,3,0,12,10,6,11,9,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step143764 : Forces 14 118 14 [1,3,0,12,10,6,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103607 : Forces 14 118 13 [1,3,0,12,10,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143763⟩, True.intro⟩, step143764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103608 : Forces 14 118 13 [1,3,0,0,10,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103609 : Forces 14 118 13 [1,3,0,0,10,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60141 : Forces 14 118 12 [1,3,0,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103606⟩, step103607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103608⟩, True.intro⟩, step103609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103610 : Forces 14 118 13 [1,3,0,0,10,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103611 : Forces 14 118 13 [1,3,12,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103612 : Forces 14 118 13 [1,3,0,12,10,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step103613 : Forces 14 118 13 [1,3,0,0,10,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103614 : Forces 14 118 13 [1,3,0,0,10,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60142 : Forces 14 118 12 [1,3,0,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103611⟩, step103612⟩, True.intro⟩, True.intro⟩, step103613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60143 : Forces 14 118 12 [1,3,0,0,10,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32214 : Forces 14 118 11 [1,3,0,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60139⟩, step60140⟩, True.intro⟩, True.intro⟩, step60141⟩, True.intro⟩, step60142⟩, True.intro⟩, step60143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60144 : Forces 14 118 12 [1,3,0,0,0,6,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step103615 : Forces 14 118 13 [1,3,11,0,0,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step143765 : Forces 14 118 14 [1,3,11,12,0,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step143766 : Forces 14 118 14 [1,3,11,12,13,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step185502 : Forces 14 118 18 [1,3,11,12,0,6,10,9,13,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185503 : Forces 14 118 18 [1,3,11,12,17,6,10,9,13,8,0,5,2] [] Required := by
  refine collision 2 5 6 10 40 ?_
  decide +kernel

theorem step185504 : Forces 14 118 18 [1,3,11,12,0,6,10,9,13,8,17,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step182418 : Forces 14 118 17 [1,3,11,12,0,6,10,9,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step185502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176452 : Forces 14 118 16 [1,3,11,12,0,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182418
  decide +kernel

theorem step166064 : Forces 14 118 15 [1,3,11,12,0,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176452
  decide +kernel

theorem step143767 : Forces 14 118 14 [1,3,11,12,0,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166064
  decide +kernel

theorem step143768 : Forces 14 118 14 [1,3,11,12,0,6,10,9,0,8,13,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step103616 : Forces 14 118 13 [1,3,11,12,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143767⟩, True.intro⟩, step143768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143769 : Forces 14 118 14 [1,3,11,0,12,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step143770 : Forces 14 118 14 [1,3,11,13,12,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step185505 : Forces 14 118 18 [1,3,11,0,12,6,10,9,13,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185506 : Forces 14 118 18 [1,3,11,17,12,6,10,9,13,8,0,5,2] [] Required := by
  refine collision 2 5 6 10 40 ?_
  decide +kernel

theorem step185507 : Forces 14 118 18 [1,3,11,0,12,6,10,9,13,8,17,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step182419 : Forces 14 118 17 [1,3,11,0,12,6,10,9,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step185505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176453 : Forces 14 118 16 [1,3,11,0,12,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182419
  decide +kernel

theorem step166065 : Forces 14 118 15 [1,3,11,0,12,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176453
  decide +kernel

theorem step143771 : Forces 14 118 14 [1,3,11,0,12,6,10,9,13,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166065
  decide +kernel

theorem step143772 : Forces 14 118 14 [1,3,11,0,12,6,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103617 : Forces 14 118 13 [1,3,11,0,12,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143771⟩, True.intro⟩, step143772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143773 : Forces 14 118 14 [1,3,11,0,0,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step185508 : Forces 14 118 18 [1,3,11,13,0,6,10,9,12,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185509 : Forces 14 118 18 [1,3,11,13,17,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 0 5 5 10 45 ?_
  decide +kernel

theorem step185510 : Forces 14 118 18 [1,3,11,13,0,6,10,9,12,8,17,5,2] [] Required := by
  refine collision 2 4 10 13 24 ?_
  decide +kernel

theorem step182420 : Forces 14 118 17 [1,3,11,13,0,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step185508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176454 : Forces 14 118 16 [1,3,11,13,0,6,10,9,12,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182420
  decide +kernel

theorem step166066 : Forces 14 118 15 [1,3,11,13,0,6,10,9,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176454
  decide +kernel

theorem step143774 : Forces 14 118 14 [1,3,11,13,0,6,10,9,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166066
  decide +kernel

theorem step143775 : Forces 14 118 14 [1,3,11,0,13,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143776 : Forces 14 118 14 [1,3,11,0,0,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103618 : Forces 14 118 13 [1,3,11,0,0,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143774⟩, step143775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103619 : Forces 14 118 13 [1,3,11,0,0,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step60145 : Forces 14 118 12 [1,3,11,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103616⟩, step103617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103618⟩, True.intro⟩, step103619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103620 : Forces 14 118 13 [1,3,0,11,0,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103621 : Forces 14 118 13 [1,3,12,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143777 : Forces 14 118 14 [1,3,0,11,12,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143778 : Forces 14 118 14 [1,3,13,11,12,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143779 : Forces 14 118 14 [1,3,0,11,12,6,10,9,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143780 : Forces 14 118 14 [1,3,0,11,12,6,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103622 : Forces 14 118 13 [1,3,0,11,12,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143779⟩, True.intro⟩, step143780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143781 : Forces 14 118 14 [1,3,0,11,0,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143782 : Forces 14 118 14 [1,3,13,11,0,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143783 : Forces 14 118 14 [1,3,0,11,13,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143784 : Forces 14 118 14 [1,3,0,11,0,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103623 : Forces 14 118 13 [1,3,0,11,0,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143782⟩, True.intro⟩, step143783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103624 : Forces 14 118 13 [1,3,0,11,0,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step60146 : Forces 14 118 12 [1,3,0,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103621⟩, True.intro⟩, step103622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103623⟩, True.intro⟩, step103624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103625 : Forces 14 118 13 [1,3,0,0,11,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103626 : Forces 14 118 13 [1,3,12,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143785 : Forces 14 118 14 [1,3,0,12,11,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143786 : Forces 14 118 14 [1,3,13,12,11,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step143787 : Forces 14 118 14 [1,3,0,12,11,6,10,9,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143788 : Forces 14 118 14 [1,3,0,12,11,6,10,9,0,8,13,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step103627 : Forces 14 118 13 [1,3,0,12,11,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143787⟩, True.intro⟩, step143788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143789 : Forces 14 118 14 [1,3,0,0,11,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143790 : Forces 14 118 14 [1,3,13,0,11,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143791 : Forces 14 118 14 [1,3,0,13,11,6,10,9,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143792 : Forces 14 118 14 [1,3,0,0,11,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103628 : Forces 14 118 13 [1,3,0,0,11,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143790⟩, step143791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103629 : Forces 14 118 13 [1,3,0,0,11,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step60147 : Forces 14 118 12 [1,3,0,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103626⟩, step103627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103628⟩, True.intro⟩, step103629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60148 : Forces 14 118 12 [1,3,0,0,0,6,10,9,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step60149 : Forces 14 118 12 [1,3,0,0,0,6,10,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32215 : Forces 14 118 11 [1,3,0,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60145⟩, step60146⟩, step60147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60148⟩, True.intro⟩, step60149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60150 : Forces 14 118 12 [1,3,0,0,0,6,0,9,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step103630 : Forces 14 118 13 [1,3,11,0,0,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step103631 : Forces 14 118 13 [1,3,11,12,0,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103632 : Forces 14 118 13 [1,3,11,0,12,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103633 : Forces 14 118 13 [1,3,11,0,0,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103634 : Forces 14 118 13 [1,3,11,0,0,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60151 : Forces 14 118 12 [1,3,11,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103631⟩, step103632⟩, True.intro⟩, step103633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103635 : Forces 14 118 13 [1,3,0,11,0,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103636 : Forces 14 118 13 [1,3,12,11,0,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103637 : Forces 14 118 13 [1,3,0,11,12,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103638 : Forces 14 118 13 [1,3,0,11,0,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103639 : Forces 14 118 13 [1,3,0,11,0,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60152 : Forces 14 118 12 [1,3,0,11,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103636⟩, True.intro⟩, step103637⟩, True.intro⟩, step103638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103640 : Forces 14 118 13 [1,3,0,0,11,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step143793 : Forces 14 118 14 [1,3,12,0,11,6,0,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143794 : Forces 14 118 14 [1,3,12,13,11,6,0,9,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step143795 : Forces 14 118 14 [1,3,12,0,11,6,13,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143796 : Forces 14 118 14 [1,3,12,0,11,6,0,9,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103641 : Forces 14 118 13 [1,3,12,0,11,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143794⟩, True.intro⟩, True.intro⟩, step143795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103642 : Forces 14 118 13 [1,3,0,12,11,6,0,9,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103643 : Forces 14 118 13 [1,3,0,0,11,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103644 : Forces 14 118 13 [1,3,0,0,11,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60153 : Forces 14 118 12 [1,3,0,0,11,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103641⟩, step103642⟩, True.intro⟩, True.intro⟩, step103643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103645 : Forces 14 118 13 [1,3,0,0,0,6,11,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step143797 : Forces 14 118 14 [1,3,12,0,0,6,11,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step166067 : Forces 14 118 15 [1,3,12,13,0,6,11,9,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step166068 : Forces 14 118 15 [1,3,12,13,14,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step166069 : Forces 14 118 15 [1,3,12,13,0,6,11,9,10,8,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step143798 : Forces 14 118 14 [1,3,12,13,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143799 : Forces 14 118 14 [1,3,12,0,13,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143800 : Forces 14 118 14 [1,3,12,0,0,6,11,9,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103646 : Forces 14 118 13 [1,3,12,0,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143798⟩, step143799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143801 : Forces 14 118 14 [1,3,0,12,0,6,11,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143802 : Forces 14 118 14 [1,3,13,12,0,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143803 : Forces 14 118 14 [1,3,0,12,13,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143804 : Forces 14 118 14 [1,3,0,12,0,6,11,9,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103647 : Forces 14 118 13 [1,3,0,12,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143802⟩, True.intro⟩, step143803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103648 : Forces 14 118 13 [1,3,0,0,12,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103649 : Forces 14 118 13 [1,3,0,0,0,6,11,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60154 : Forces 14 118 12 [1,3,0,0,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103646⟩, step103647⟩, step103648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60155 : Forces 14 118 12 [1,3,0,0,0,6,0,9,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32216 : Forces 14 118 11 [1,3,0,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step60150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60151⟩, step60152⟩, step60153⟩, True.intro⟩, step60154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32217 : Forces 14 118 11 [1,3,0,0,0,6,0,9,0,8,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step17413 : Forces 14 118 10 [1,3,0,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32212⟩, step32213⟩, step32214⟩, True.intro⟩, step32215⟩, True.intro⟩, step32216⟩, True.intro⟩, step32217⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
