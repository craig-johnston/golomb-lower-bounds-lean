import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42702 : Forces 14 118 11 [3,1,0,0,0,8,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step129717 : Forces 14 118 13 [3,1,10,0,0,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step129718 : Forces 14 118 13 [3,1,10,12,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step158991 : Forces 14 118 14 [3,1,10,0,12,8,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158992 : Forces 14 118 14 [3,1,10,13,12,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158993 : Forces 14 118 14 [3,1,10,0,12,8,13,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c68841842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step180360 : Forces 14 118 16 [3,1,10,0,12,8,0,6,13,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184673 : Forces 14 118 17 [3,1,10,15,12,8,0,6,13,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184674 : Forces 14 118 17 [3,1,10,15,12,8,16,6,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step184675 : Forces 14 118 17 [3,1,10,15,12,8,0,6,13,9,16,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step180361 : Forces 14 118 16 [3,1,10,15,12,8,0,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step184673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184676 : Forces 14 118 17 [3,1,10,0,12,8,15,6,13,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184677 : Forces 14 118 17 [3,1,10,16,12,8,15,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step184678 : Forces 14 118 17 [3,1,10,0,12,8,15,6,13,9,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step180362 : Forces 14 118 16 [3,1,10,0,12,8,15,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step184676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180363 : Forces 14 118 16 [3,1,10,0,12,8,0,6,13,9,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step172831 : Forces 14 118 15 [3,1,10,0,12,8,0,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step180360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180361⟩, True.intro⟩, True.intro⟩, step180362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158994 : Forces 14 118 14 [3,1,10,0,12,8,0,6,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172831
  decide +kernel

theorem step158995 : Forces 14 118 14 [3,1,10,0,12,8,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step129719 : Forces 14 118 13 [3,1,10,0,12,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step158991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158992⟩, True.intro⟩, True.intro⟩, step158993⟩, True.intro⟩, step158994⟩, True.intro⟩, step158995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129720 : Forces 14 118 13 [3,1,10,0,0,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step129721 : Forces 14 118 13 [3,1,10,0,0,8,0,6,12,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51320e61a58841842082102),(1666,p 0x1ce7162108)] ?_
  decide +kernel

theorem step129722 : Forces 14 118 13 [3,1,10,0,0,8,0,6,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0xa94941120e61a58841842082102),(1,p 0x99294111ce61a2108),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step81572 : Forces 14 118 12 [3,1,10,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step129717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129718⟩, step129719⟩, True.intro⟩, step129720⟩, True.intro⟩, step129721⟩, True.intro⟩, step129722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42703 : Forces 14 118 11 [3,1,10,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step81572
  decide +kernel

theorem step42704 : Forces 14 118 11 [3,1,0,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step81573 : Forces 14 118 12 [3,1,0,0,10,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158996 : Forces 14 118 14 [3,1,11,0,10,8,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158997 : Forces 14 118 14 [3,1,11,13,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172832 : Forces 14 118 15 [3,1,11,0,10,8,13,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172833 : Forces 14 118 15 [3,1,11,14,10,8,13,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step184679 : Forces 14 118 17 [3,1,11,0,10,8,13,6,14,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184680 : Forces 14 118 17 [3,1,11,16,10,8,13,6,14,9,0,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step184681 : Forces 14 118 17 [3,1,11,0,10,8,13,6,14,9,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step180364 : Forces 14 118 16 [3,1,11,0,10,8,13,6,14,9,0,5,2] [] Required := by
  refine splitGap ?_ step184679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172834 : Forces 14 118 15 [3,1,11,0,10,8,13,6,14,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180364
  decide +kernel

theorem step172835 : Forces 14 118 15 [3,1,11,0,10,8,13,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step158998 : Forces 14 118 14 [3,1,11,0,10,8,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172834⟩, True.intro⟩, step172835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172836 : Forces 14 118 15 [3,1,11,0,10,8,0,6,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172837 : Forces 14 118 15 [3,1,11,14,10,8,0,6,13,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step172838 : Forces 14 118 15 [3,1,11,0,10,8,14,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step172839 : Forces 14 118 15 [3,1,11,0,10,8,0,6,13,9,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158999 : Forces 14 118 14 [3,1,11,0,10,8,0,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step172836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172837⟩, True.intro⟩, True.intro⟩, step172838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159000 : Forces 14 118 14 [3,1,11,0,10,8,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step129723 : Forces 14 118 13 [3,1,11,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step158996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158997⟩, True.intro⟩, True.intro⟩, step158998⟩, True.intro⟩, step158999⟩, True.intro⟩, step159000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81574 : Forces 14 118 12 [3,1,11,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129723
  decide +kernel

theorem step81575 : Forces 14 118 12 [3,1,0,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839841ca24418820c2)] ?_
  decide +kernel

theorem step129724 : Forces 14 118 13 [3,1,0,0,10,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172840 : Forces 14 118 15 [3,1,12,0,10,8,11,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172841 : Forces 14 118 15 [3,1,12,14,10,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172842 : Forces 14 118 15 [3,1,12,0,10,8,11,6,14,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step172843 : Forces 14 118 15 [3,1,12,0,10,8,11,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159001 : Forces 14 118 14 [3,1,12,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172842⟩, True.intro⟩, step172843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129725 : Forces 14 118 13 [3,1,12,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159001
  decide +kernel

theorem step129726 : Forces 14 118 13 [3,1,0,12,10,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129727 : Forces 14 118 13 [3,1,0,0,10,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129728 : Forces 14 118 13 [3,1,0,0,10,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81576 : Forces 14 118 12 [3,1,0,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step129724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129725⟩, step129726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129727⟩, True.intro⟩, step129728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81577 : Forces 14 118 12 [3,1,0,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step81578 : Forces 14 118 12 [3,1,0,0,10,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42705 : Forces 14 118 11 [3,1,0,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81574⟩, step81575⟩, True.intro⟩, True.intro⟩, step81576⟩, True.intro⟩, step81577⟩, True.intro⟩, step81578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42706 : Forces 14 118 11 [3,1,0,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44d2c518820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step42707 : Forces 14 118 11 [3,1,0,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42708 : Forces 14 118 11 [3,1,0,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22573 : Forces 14 118 10 [3,1,0,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42703⟩, step42704⟩, step42705⟩, True.intro⟩, step42706⟩, True.intro⟩, step42707⟩, True.intro⟩, step42708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42709 : Forces 14 118 11 [3,1,0,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step42710 : Forces 14 118 11 [3,1,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step81579 : Forces 14 118 12 [3,1,0,10,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81580 : Forces 14 118 12 [3,1,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(377,p 0x1b5ca4a0990730f18a40a51852882942),(566,p 0x36a94941320e61e3148),(378,p 0x36a94941120e61a3148),(943,p 0xaa64a50447398314a),(755,p 0x154c94a0294a)] ?_
  decide +kernel

theorem step129729 : Forces 14 118 13 [3,1,0,10,11,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129730 : Forces 14 118 13 [3,1,12,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159002 : Forces 14 118 14 [3,1,0,10,11,8,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159003 : Forces 14 118 14 [3,1,13,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159004 : Forces 14 118 14 [3,1,0,10,11,8,12,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159005 : Forces 14 118 14 [3,1,0,10,11,8,12,6,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step129731 : Forces 14 118 13 [3,1,0,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step159002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159004⟩, step159005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129732 : Forces 14 118 13 [3,1,0,10,11,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129733 : Forces 14 118 13 [3,1,0,10,11,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81581 : Forces 14 118 12 [3,1,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129731⟩, True.intro⟩, step129732⟩, step129733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129734 : Forces 14 118 13 [3,1,0,10,0,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129735 : Forces 14 118 13 [3,1,12,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159006 : Forces 14 118 14 [3,1,0,10,12,8,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159007 : Forces 14 118 14 [3,1,13,10,12,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159008 : Forces 14 118 14 [3,1,0,10,12,8,11,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159009 : Forces 14 118 14 [3,1,0,10,12,8,11,6,0,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step129736 : Forces 14 118 13 [3,1,0,10,12,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step159006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159008⟩, step159009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159010 : Forces 14 118 14 [3,1,0,10,0,8,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159011 : Forces 14 118 14 [3,1,13,10,0,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180365 : Forces 14 118 16 [3,1,0,10,13,8,11,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180366 : Forces 14 118 16 [3,1,15,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180367 : Forces 14 118 16 [3,1,0,10,13,8,11,6,12,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172844 : Forces 14 118 15 [3,1,0,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step180365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159012 : Forces 14 118 14 [3,1,0,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172844
  decide +kernel

theorem step159013 : Forces 14 118 14 [3,1,0,10,0,8,11,6,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step129737 : Forces 14 118 13 [3,1,0,10,0,8,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step159010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159011⟩, True.intro⟩, step159012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129738 : Forces 14 118 13 [3,1,0,10,0,8,11,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step81582 : Forces 14 118 12 [3,1,0,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129735⟩, True.intro⟩, step129736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129737⟩, step129738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129739 : Forces 14 118 13 [3,1,0,10,0,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129740 : Forces 14 118 13 [3,1,12,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159014 : Forces 14 118 14 [3,1,0,10,12,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159015 : Forces 14 118 14 [3,1,13,10,12,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159016 : Forces 14 118 14 [3,1,0,10,12,8,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step159017 : Forces 14 118 14 [3,1,0,10,12,8,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step129741 : Forces 14 118 13 [3,1,0,10,12,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step159014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159016⟩, True.intro⟩, True.intro⟩, step159017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159018 : Forces 14 118 14 [3,1,0,10,0,8,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159019 : Forces 14 118 14 [3,1,13,10,0,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180368 : Forces 14 118 16 [3,1,0,10,13,8,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180369 : Forces 14 118 16 [3,1,15,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180370 : Forces 14 118 16 [3,1,0,10,13,8,12,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172845 : Forces 14 118 15 [3,1,0,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step180368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159020 : Forces 14 118 14 [3,1,0,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172845
  decide +kernel

theorem step159021 : Forces 14 118 14 [3,1,0,10,0,8,12,6,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step129742 : Forces 14 118 13 [3,1,0,10,0,8,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step159018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159019⟩, True.intro⟩, step159020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129743 : Forces 14 118 13 [3,1,0,10,0,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81583 : Forces 14 118 12 [3,1,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step129739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129740⟩, True.intro⟩, step129741⟩, True.intro⟩, step129742⟩, True.intro⟩, True.intro⟩, step129743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81584 : Forces 14 118 12 [3,1,0,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step42711 : Forces 14 118 11 [3,1,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81580⟩, True.intro⟩, step81581⟩, True.intro⟩, step81582⟩, True.intro⟩, step81583⟩, step81584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81585 : Forces 14 118 12 [3,1,0,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step81586 : Forces 14 118 12 [3,1,11,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x6d525282239cc2c420c2104),(2,p 0xba64a504473982108),(2,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step129744 : Forces 14 118 13 [3,1,0,11,10,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129745 : Forces 14 118 13 [3,1,12,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129746 : Forces 14 118 13 [3,1,0,11,10,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step129747 : Forces 14 118 13 [3,1,0,11,10,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129748 : Forces 14 118 13 [3,1,0,11,10,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81587 : Forces 14 118 12 [3,1,0,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129746⟩, True.intro⟩, step129747⟩, step129748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81588 : Forces 14 118 12 [3,1,0,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e292612929134618830c2),(345,p 0x6d5292812938d24418818c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step129749 : Forces 14 118 13 [3,1,0,0,10,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129750 : Forces 14 118 13 [3,1,12,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129751 : Forces 14 118 13 [3,1,0,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129752 : Forces 14 118 13 [3,1,0,0,10,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step129753 : Forces 14 118 13 [3,1,0,0,10,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step81589 : Forces 14 118 12 [3,1,0,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step129749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129750⟩, step129751⟩, True.intro⟩, True.intro⟩, step129752⟩, True.intro⟩, True.intro⟩, step129753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81590 : Forces 14 118 12 [3,1,0,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e60e728d24418820c2)] ?_
  decide +kernel

theorem step42712 : Forces 14 118 11 [3,1,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81586⟩, step81587⟩, True.intro⟩, True.intro⟩, step81588⟩, True.intro⟩, step81589⟩, step81590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42713 : Forces 14 118 11 [3,1,0,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step42714 : Forces 14 118 11 [3,1,0,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42715 : Forces 14 118 11 [3,1,0,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22574 : Forces 14 118 10 [3,1,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42710⟩, step42711⟩, step42712⟩, True.intro⟩, step42713⟩, True.intro⟩, step42714⟩, step42715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22575 : Forces 14 118 10 [3,1,0,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step22576 : Forces 14 118 10 [3,1,9,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6a94940949c8a258a41842082102),(1428,p 0x5d54c94a06962108)] ?_
  decide +kernel

theorem step42716 : Forces 14 118 11 [3,1,0,9,0,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step42717 : Forces 14 118 11 [3,1,10,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step81591 : Forces 14 118 12 [3,1,0,9,10,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81592 : Forces 14 118 12 [3,1,11,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step81593 : Forces 14 118 12 [3,1,0,9,10,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step129754 : Forces 14 118 13 [3,1,0,9,10,0,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129755 : Forces 14 118 13 [3,1,12,9,10,0,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step129756 : Forces 14 118 13 [3,1,0,9,10,12,8,6,11,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129757 : Forces 14 118 13 [3,1,0,9,10,0,8,6,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129758 : Forces 14 118 13 [3,1,0,9,10,0,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81594 : Forces 14 118 12 [3,1,0,9,10,0,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129755⟩, True.intro⟩, True.intro⟩, step129756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129757⟩, step129758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81595 : Forces 14 118 12 [3,1,0,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2)] ?_
  decide +kernel

theorem step129759 : Forces 14 118 13 [3,1,0,9,10,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129760 : Forces 14 118 13 [3,1,12,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159022 : Forces 14 118 14 [3,1,0,9,10,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159023 : Forces 14 118 14 [3,1,13,9,10,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step159024 : Forces 14 118 14 [3,1,0,9,10,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step159025 : Forces 14 118 14 [3,1,0,9,10,12,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step129761 : Forces 14 118 13 [3,1,0,9,10,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step159022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159024⟩, step159025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129762 : Forces 14 118 13 [3,1,0,9,10,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step129763 : Forces 14 118 13 [3,1,0,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81596 : Forces 14 118 12 [3,1,0,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step129759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129760⟩, True.intro⟩, True.intro⟩, step129761⟩, True.intro⟩, True.intro⟩, step129762⟩, step129763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42718 : Forces 14 118 11 [3,1,0,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81592⟩, True.intro⟩, True.intro⟩, step81593⟩, True.intro⟩, True.intro⟩, step81594⟩, step81595⟩, step81596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42719 : Forces 14 118 11 [3,1,0,9,0,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step81597 : Forces 14 118 12 [3,1,0,9,0,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81598 : Forces 14 118 12 [3,1,11,9,0,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step129764 : Forces 14 118 13 [3,1,0,9,11,0,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129765 : Forces 14 118 13 [3,1,12,9,11,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129766 : Forces 14 118 13 [3,1,0,9,11,12,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129767 : Forces 14 118 13 [3,1,0,9,11,0,8,6,10,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step159026 : Forces 14 118 14 [3,1,0,9,11,0,8,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159027 : Forces 14 118 14 [3,1,13,9,11,0,8,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159028 : Forces 14 118 14 [3,1,0,9,11,13,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step159029 : Forces 14 118 14 [3,1,0,9,11,0,8,6,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129768 : Forces 14 118 13 [3,1,0,9,11,0,8,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step159026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159027⟩, True.intro⟩, True.intro⟩, step159028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81599 : Forces 14 118 12 [3,1,0,9,11,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129765⟩, True.intro⟩, True.intro⟩, step129766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129767⟩, step129768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129769 : Forces 14 118 13 [3,1,0,9,0,11,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129770 : Forces 14 118 13 [3,1,12,9,0,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129771 : Forces 14 118 13 [3,1,0,9,12,11,8,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x36d9aa48b520528e2c518828c2),(317,p 0x36d96a48a520528e2c518828c2),(477,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129772 : Forces 14 118 13 [3,1,0,9,0,11,8,6,10,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129773 : Forces 14 118 13 [3,1,0,9,0,11,8,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81600 : Forces 14 118 12 [3,1,0,9,0,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129770⟩, True.intro⟩, step129771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129772⟩, step129773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81601 : Forces 14 118 12 [3,1,0,9,0,0,8,6,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81602 : Forces 14 118 12 [3,1,0,9,0,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42720 : Forces 14 118 11 [3,1,0,9,0,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81598⟩, True.intro⟩, step81599⟩, step81600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81601⟩, step81602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42721 : Forces 14 118 11 [3,1,0,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81603 : Forces 14 118 12 [3,1,0,9,0,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step81604 : Forces 14 118 12 [3,1,11,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129774 : Forces 14 118 13 [3,1,0,9,11,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129775 : Forces 14 118 13 [3,1,12,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step129776 : Forces 14 118 13 [3,1,0,9,11,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step159030 : Forces 14 118 14 [3,1,0,9,11,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159031 : Forces 14 118 14 [3,1,13,9,11,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184682 : Forces 14 118 17 [3,1,0,9,11,13,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184683 : Forces 14 118 17 [3,1,16,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184684 : Forces 14 118 17 [3,1,0,9,11,13,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180371 : Forces 14 118 16 [3,1,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step184682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172846 : Forces 14 118 15 [3,1,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180371
  decide +kernel

theorem step159032 : Forces 14 118 14 [3,1,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step172846
  decide +kernel

theorem step159033 : Forces 14 118 14 [3,1,0,9,11,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129777 : Forces 14 118 13 [3,1,0,9,11,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step159030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159031⟩, True.intro⟩, True.intro⟩, step159032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129778 : Forces 14 118 13 [3,1,0,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81605 : Forces 14 118 12 [3,1,0,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129775⟩, True.intro⟩, True.intro⟩, step129776⟩, True.intro⟩, True.intro⟩, step129777⟩, step129778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129779 : Forces 14 118 13 [3,1,0,9,0,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129780 : Forces 14 118 13 [3,1,12,9,0,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step159034 : Forces 14 118 14 [3,1,0,9,12,11,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159035 : Forces 14 118 14 [3,1,13,9,12,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159036 : Forces 14 118 14 [3,1,0,9,12,11,8,6,13,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159037 : Forces 14 118 14 [3,1,0,9,12,11,8,6,0,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step129781 : Forces 14 118 13 [3,1,0,9,12,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step159034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159036⟩, step159037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159038 : Forces 14 118 14 [3,1,0,9,0,11,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159039 : Forces 14 118 14 [3,1,13,9,0,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184685 : Forces 14 118 17 [3,1,0,9,13,11,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184686 : Forces 14 118 17 [3,1,16,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184687 : Forces 14 118 17 [3,1,0,9,13,11,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180372 : Forces 14 118 16 [3,1,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step184685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172847 : Forces 14 118 15 [3,1,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180372
  decide +kernel

theorem step159040 : Forces 14 118 14 [3,1,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step172847
  decide +kernel

theorem step159041 : Forces 14 118 14 [3,1,0,9,0,11,8,6,12,13,10,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step129782 : Forces 14 118 13 [3,1,0,9,0,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step159038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159039⟩, True.intro⟩, step159040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129783 : Forces 14 118 13 [3,1,0,9,0,11,8,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step81606 : Forces 14 118 12 [3,1,0,9,0,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129780⟩, True.intro⟩, step129781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129782⟩, step129783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81607 : Forces 14 118 12 [3,1,0,9,0,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81608 : Forces 14 118 12 [3,1,0,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step42722 : Forces 14 118 11 [3,1,0,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81604⟩, True.intro⟩, step81605⟩, step81606⟩, True.intro⟩, True.intro⟩, step81607⟩, step81608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22577 : Forces 14 118 10 [3,1,0,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42717⟩, True.intro⟩, step42718⟩, step42719⟩, True.intro⟩, True.intro⟩, step42720⟩, step42721⟩, step42722⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
