import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27970 : Forces 14 118 11 [1,3,8,0,0,5,0,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step27971 : Forces 14 118 11 [1,3,8,10,0,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a2aaa641cc3c62902946),(1,p 0xd9ab51555320e61e3148),(1,p 0xd96b5154d11ce61a3148),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step27972 : Forces 14 118 11 [1,3,8,0,10,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 9998 [(256,p 0x6cd5a8daaa92730939478c41862083102),(513,p 0x6cd5a8daa990730839478c41862083102),(3077,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step27973 : Forces 14 118 11 [1,3,8,0,0,5,10,0,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa4a0e21061e68841842082102),(1428,p 0x16b59521081a2108)] ?_
  decide +kernel

theorem step134721 : Forces 14 118 14 [1,3,8,0,0,5,0,10,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step134722 : Forces 14 118 14 [1,3,8,13,0,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282241cc3c62902946),(1,p 0x6cb5a8a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step161636 : Forces 14 118 15 [1,3,8,0,13,5,0,10,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step161637 : Forces 14 118 15 [1,3,8,14,13,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step161638 : Forces 14 118 15 [1,3,8,0,13,5,14,10,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a068841842082102)] ?_
  decide +kernel

theorem step174124 : Forces 14 118 16 [1,3,8,0,13,5,0,10,14,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174125 : Forces 14 118 16 [1,3,8,15,13,5,0,10,14,6,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab48c5a0a94730839439c8),(1,p 0x1b356a1ab48b5a0a94730839439c8),(3,p 0x1b356a1ab48b5a0a92730839439c8),(1,p 0xd9ab50d5a4a92730839439c8),(1,p 0x6cd5a86ad254839841ca),(1,p 0x6cd5a85ad254839841ca),(4,p 0x366ad444839839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step174126 : Forces 14 118 16 [1,3,8,0,13,5,15,10,14,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174127 : Forces 14 118 16 [1,3,8,0,13,5,0,10,14,6,15,7,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step161639 : Forces 14 118 15 [1,3,8,0,13,5,0,10,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step174124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174125⟩, True.intro⟩, True.intro⟩, step174126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161640 : Forces 14 118 15 [1,3,8,0,13,5,0,10,0,6,14,7,2] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step134723 : Forces 14 118 14 [1,3,8,0,13,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step161636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161637⟩, True.intro⟩, True.intro⟩, step161638⟩, True.intro⟩, step161639⟩, True.intro⟩, step161640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134724 : Forces 14 118 14 [1,3,8,0,0,5,13,10,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step161641 : Forces 14 118 15 [1,3,8,0,0,5,0,10,13,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step161642 : Forces 14 118 15 [1,3,8,14,0,5,0,10,13,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51120e61a2948),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step161643 : Forces 14 118 15 [1,3,8,0,14,5,0,10,13,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step161644 : Forces 14 118 15 [1,3,8,0,0,5,14,10,13,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step161645 : Forces 14 118 15 [1,3,8,0,0,5,0,10,13,6,14,7,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step134725 : Forces 14 118 14 [1,3,8,0,0,5,0,10,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step161641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161642⟩, step161643⟩, True.intro⟩, step161644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134726 : Forces 14 118 14 [1,3,8,0,0,5,0,10,0,6,13,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step90537 : Forces 14 118 13 [1,3,8,0,0,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134722⟩, step134723⟩, True.intro⟩, step134724⟩, True.intro⟩, step134725⟩, True.intro⟩, step134726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51592 : Forces 14 118 12 [1,3,8,0,0,5,0,10,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step90537
  decide +kernel

theorem step27974 : Forces 14 118 11 [1,3,8,0,0,5,0,10,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step51592
  decide +kernel

theorem step27975 : Forces 14 118 11 [1,3,8,0,0,5,0,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step27976 : Forces 14 118 11 [1,3,8,0,0,5,0,0,0,6,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step14806 : Forces 14 118 10 [1,3,8,0,0,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27971⟩, step27972⟩, True.intro⟩, step27973⟩, step27974⟩, step27975⟩, True.intro⟩, step27976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7133 : Forces 14 118 9 [1,3,8,0,0,5,0,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14806
  decide +kernel

theorem step7134 : Forces 14 118 9 [1,3,0,8,0,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(283,p 0xd9ab51b5d528e622414834618830c2),(94,p 0xd9ab51b5d524e622394834618830c2),(95,p 0xd9ab51b5d524e622394834518828c2),(754,p 0xd9ab51755320e61e314824418820c2),(189,p 0x2239ce)] ?_
  decide +kernel

theorem step27977 : Forces 14 118 11 [1,3,0,0,8,5,0,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27978 : Forces 14 118 11 [1,3,10,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step27979 : Forces 14 118 11 [1,3,0,10,8,5,0,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51593 : Forces 14 118 12 [1,3,0,0,8,5,10,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51594 : Forces 14 118 12 [1,3,11,0,8,5,10,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51595 : Forces 14 118 12 [1,3,0,11,8,5,10,0,0,6,0,7,2] [] Required := by
  refine priced 3334 [(145,p 0x366ad46d72907128308414420834618830c2),(145,p 0x1b356a36b948389418420a34518828c2),(48,p 0x6cd5a8aa6420e1c318818c2),(145,p 0xb5ac4210)] ?_
  decide +kernel

theorem step90538 : Forces 14 118 13 [1,3,0,0,8,5,10,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90539 : Forces 14 118 13 [1,3,12,0,8,5,10,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90540 : Forces 14 118 13 [1,3,0,12,8,5,10,11,0,6,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0xd9ab51b2d2814938a4984a4a3c618830c2),(448,p 0x6cd5a8b94940a49c4a4c24418820c2),(896,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90541 : Forces 14 118 13 [1,3,0,0,8,5,10,11,12,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step90542 : Forces 14 118 13 [1,3,0,0,8,5,10,11,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step51596 : Forces 14 118 12 [1,3,0,0,8,5,10,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90539⟩, step90540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90541⟩, True.intro⟩, step90542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90543 : Forces 14 118 13 [1,3,0,0,8,5,10,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step90544 : Forces 14 118 13 [1,3,12,0,8,5,10,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90545 : Forces 14 118 13 [1,3,0,12,8,5,10,0,11,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90546 : Forces 14 118 13 [1,3,0,0,8,5,10,12,11,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step90547 : Forces 14 118 13 [1,3,0,0,8,5,10,0,11,6,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e250610828f2c418820c2),(1,p 0x12840b1c318818c2)] ?_
  decide +kernel

theorem step51597 : Forces 14 118 12 [1,3,0,0,8,5,10,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step90543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90544⟩, step90545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90546⟩, True.intro⟩, True.intro⟩, step90547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51598 : Forces 14 118 12 [1,3,0,0,8,5,10,0,0,6,11,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step27980 : Forces 14 118 11 [1,3,0,0,8,5,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51594⟩, step51595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51596⟩, step51597⟩, True.intro⟩, step51598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51599 : Forces 14 118 12 [1,3,0,0,8,5,0,10,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90548 : Forces 14 118 13 [1,3,11,0,8,5,0,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step90549 : Forces 14 118 13 [1,3,11,12,8,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step90550 : Forces 14 118 13 [1,3,11,0,8,5,12,10,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step90551 : Forces 14 118 13 [1,3,11,0,8,5,0,10,12,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step90552 : Forces 14 118 13 [1,3,11,0,8,5,0,10,0,6,12,7,2] [] Required := by
  refine priced 5000 [(769,p 0x5ca4a0890730739468841842082102),(385,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step51600 : Forces 14 118 12 [1,3,11,0,8,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90549⟩, True.intro⟩, True.intro⟩, step90550⟩, True.intro⟩, step90551⟩, True.intro⟩, step90552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51601 : Forces 14 118 12 [1,3,0,11,8,5,0,10,0,6,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step90553 : Forces 14 118 13 [1,3,0,0,8,5,11,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90554 : Forces 14 118 13 [1,3,12,0,8,5,11,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90555 : Forces 14 118 13 [1,3,0,12,8,5,11,10,0,6,0,7,2] [] Required := by
  refine priced 10002 [(439,p 0xd9ab51b2d2814938a4984a4a34618830c2),(87,p 0x6cd5a8c94940a49c4a4c24418820c2),(702,p 0x366ad45c94a04a4e24418820c2)] ?_
  decide +kernel

theorem step90556 : Forces 14 118 13 [1,3,0,0,8,5,11,10,12,6,0,7,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step90557 : Forces 14 118 13 [1,3,0,0,8,5,11,10,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step51602 : Forces 14 118 12 [1,3,0,0,8,5,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90554⟩, step90555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90556⟩, True.intro⟩, step90557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51603 : Forces 14 118 12 [1,3,0,0,8,5,0,10,11,6,0,7,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51604 : Forces 14 118 12 [1,3,0,0,8,5,0,10,0,6,11,7,2] [] Required := by
  refine priced 9999 [(192,p 0xd9a941528e612728f34618830c2),(962,p 0xb94941120e60e728d24418820c2),(192,p 0xa94941120e60e728d24318818c2),(192,p 0xa94941120e60e728d1c318818c2),(193,p 0xa94941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step27981 : Forces 14 118 11 [1,3,0,0,8,5,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51600⟩, step51601⟩, True.intro⟩, True.intro⟩, step51602⟩, True.intro⟩, step51603⟩, True.intro⟩, step51604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27982 : Forces 14 118 11 [1,3,0,0,8,5,0,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(175,p 0x6cd5a86ad26d528e612728f34618830c2),(527,p 0x6cd5a86ad25d528e612728f34618830c2),(175,p 0x6cd5a85ad255120e60e728d1c318818c2),(351,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step27983 : Forces 14 118 11 [1,3,0,0,8,5,0,0,0,6,10,7,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14807 : Forces 14 118 10 [1,3,0,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27978⟩, step27979⟩, True.intro⟩, True.intro⟩, step27980⟩, step27981⟩, step27982⟩, True.intro⟩, step27983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7135 : Forces 14 118 9 [1,3,0,0,8,5,0,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14807
  decide +kernel

theorem step27984 : Forces 14 118 11 [1,3,0,0,0,5,8,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step27985 : Forces 14 118 11 [1,3,10,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step51605 : Forces 14 118 12 [1,3,0,10,0,5,8,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51606 : Forces 14 118 12 [1,3,11,10,0,5,8,0,0,6,0,7,2] [] Required := by
  refine priced 10002 [(268,p 0x366ad46d529071483111ca40e51862883142),(89,p 0x6cd5a8baa4a0e21061e3148),(1072,p 0x6cd5a8aaa4a0e21061e3148),(89,p 0x6cd5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step51607 : Forces 14 118 12 [1,3,0,10,11,5,8,0,0,6,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x366ad46d72907128308414420834618830c2),(1,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51754941c420c24418820c2)] ?_
  decide +kernel

theorem step51608 : Forces 14 118 12 [1,3,0,10,0,5,8,11,0,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51609 : Forces 14 118 12 [1,3,0,10,0,5,8,0,11,6,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(1,p 0x366ad435692a520e290622394834518828c2),(3,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step51610 : Forces 14 118 12 [1,3,0,10,0,5,8,0,0,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step27986 : Forces 14 118 11 [1,3,0,10,0,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51606⟩, True.intro⟩, step51607⟩, True.intro⟩, True.intro⟩, step51608⟩, step51609⟩, True.intro⟩, step51610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51611 : Forces 14 118 12 [1,3,0,0,10,5,8,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51612 : Forces 14 118 12 [1,3,11,0,10,5,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51613 : Forces 14 118 12 [1,3,0,11,10,5,8,0,0,6,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step90558 : Forces 14 118 13 [1,3,0,0,10,5,8,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90559 : Forces 14 118 13 [1,3,12,0,10,5,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90560 : Forces 14 118 13 [1,3,0,12,10,5,8,11,0,6,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0xd9ab51b2d2814938a4984a4a3c618830c2),(448,p 0x6cd5a8b94940a49c4a4c24418820c2),(896,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90561 : Forces 14 118 13 [1,3,0,0,10,5,8,11,12,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step90562 : Forces 14 118 13 [1,3,0,0,10,5,8,11,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step51614 : Forces 14 118 12 [1,3,0,0,10,5,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90559⟩, step90560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90561⟩, True.intro⟩, step90562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90563 : Forces 14 118 13 [1,3,0,0,10,5,8,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step90564 : Forces 14 118 13 [1,3,12,0,10,5,8,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90565 : Forces 14 118 13 [1,3,0,12,10,5,8,0,11,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90566 : Forces 14 118 13 [1,3,0,0,10,5,8,12,11,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step90567 : Forces 14 118 13 [1,3,0,0,10,5,8,0,11,6,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e250610828f2c418820c2),(1,p 0x12840b1c318818c2)] ?_
  decide +kernel

theorem step51615 : Forces 14 118 12 [1,3,0,0,10,5,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step90563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90564⟩, step90565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90566⟩, True.intro⟩, True.intro⟩, step90567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51616 : Forces 14 118 12 [1,3,0,0,10,5,8,0,0,6,11,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step27987 : Forces 14 118 11 [1,3,0,0,10,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51612⟩, step51613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51614⟩, step51615⟩, True.intro⟩, step51616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51617 : Forces 14 118 12 [1,3,0,0,0,5,8,10,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step90568 : Forces 14 118 13 [1,3,11,0,0,5,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step90569 : Forces 14 118 13 [1,3,11,12,0,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step90570 : Forces 14 118 13 [1,3,11,0,12,5,8,10,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step90571 : Forces 14 118 13 [1,3,11,0,0,5,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step90572 : Forces 14 118 13 [1,3,11,0,0,5,8,10,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step51618 : Forces 14 118 12 [1,3,11,0,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90569⟩, step90570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90571⟩, True.intro⟩, step90572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51619 : Forces 14 118 12 [1,3,0,11,0,5,8,10,0,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step90573 : Forces 14 118 13 [1,3,0,0,11,5,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90574 : Forces 14 118 13 [1,3,12,0,11,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step90575 : Forces 14 118 13 [1,3,0,12,11,5,8,10,0,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step90576 : Forces 14 118 13 [1,3,0,0,11,5,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step90577 : Forces 14 118 13 [1,3,0,0,11,5,8,10,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step51620 : Forces 14 118 12 [1,3,0,0,11,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90574⟩, step90575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90576⟩, True.intro⟩, step90577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51621 : Forces 14 118 12 [1,3,0,0,0,5,8,10,11,6,0,7,2] [] Required := by
  refine priced 10001 [(581,p 0xd9ab50d5a45ad044f34518828c2),(31,p 0x6cd5a86ad244d2c418820c2),(137,p 0x6cd5a862d23cd2c418820c2),(31,p 0x6cd5a862d23cd24418820c2),(321,p 0x366ad43cd24418820c2),(107,p 0x366ad43cb24318818c2),(31,p 0x294a1c318818c2),(351,p 0x529418c6),(31,p 0x18c6)] ?_
  decide +kernel

theorem step51622 : Forces 14 118 12 [1,3,0,0,0,5,8,10,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27988 : Forces 14 118 11 [1,3,0,0,0,5,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51618⟩, step51619⟩, step51620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51621⟩, True.intro⟩, step51622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51623 : Forces 14 118 12 [1,3,0,0,0,5,8,0,10,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step51624 : Forces 14 118 12 [1,3,11,0,0,5,8,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step51625 : Forces 14 118 12 [1,3,0,11,0,5,8,0,10,6,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(1,p 0x366ad435692a520e290622394834518828c2),(3,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step51626 : Forces 14 118 12 [1,3,0,0,11,5,8,0,10,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step51627 : Forces 14 118 12 [1,3,0,0,0,5,8,11,10,6,0,7,2] [] Required := by
  refine priced 100 [(1,p 0xd9ab50d5a462d044f34618830c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0x6cd5a86ad244f34518828c2),(1,p 0x6cd5a86ad244d2c418820c2),(1,p 0x6cd5a85ad244d2c418820c2),(3,p 0x366ad43cb24418820c2),(1,p 0x366ad43cb24318818c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step51628 : Forces 14 118 12 [1,3,0,0,0,5,8,0,10,6,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step27989 : Forces 14 118 11 [1,3,0,0,0,5,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step51623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51624⟩, step51625⟩, step51626⟩, True.intro⟩, True.intro⟩, step51627⟩, True.intro⟩, True.intro⟩, step51628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27990 : Forces 14 118 11 [1,3,0,0,0,5,8,0,0,6,10,7,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step14808 : Forces 14 118 10 [1,3,0,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27985⟩, step27986⟩, step27987⟩, True.intro⟩, True.intro⟩, step27988⟩, step27989⟩, True.intro⟩, step27990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7136 : Forces 14 118 9 [1,3,0,0,0,5,8,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14808
  decide +kernel

end Pure14L118
