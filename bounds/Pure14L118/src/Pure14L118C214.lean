import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6980 : Forces 14 118 9 [1,3,0,0,6,5,0,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step6981 : Forces 14 118 9 [1,3,8,0,6,5,0,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step6982 : Forces 14 118 9 [1,3,0,8,6,5,0,0,0,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xdb6dae992730939441c834618830c2),(417,p 0x36aa699e39cc)] ?_
  decide +kernel

theorem step6983 : Forces 14 118 9 [1,3,0,0,6,5,8,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(89,p 0xdb6db65a0e29061482913c718838c2),(59,p 0xdb6dae520e29061282913c718838c2),(503,p 0xdb6daa520e250612828f34518828c2),(89,p 0xdb6aa6420e210610828d24318818c2),(325,p 0x6d7553210710830b1c318818c2),(473,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step27735 : Forces 14 118 11 [1,3,0,0,6,5,0,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27736 : Forces 14 118 11 [1,3,10,0,6,5,0,8,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6db54a4a0990730839468a41852082902),(1,p 0xbaa992940739c2108),(2,p 0x175494a439ce),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27737 : Forces 14 118 11 [1,3,0,10,6,5,0,8,0,0,0,7,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step27738 : Forces 14 118 11 [1,3,0,0,6,5,10,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step27739 : Forces 14 118 11 [1,3,0,0,6,5,0,8,10,0,0,7,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41528e612728f34618830c2),(180,p 0x6db354916a41524e612728f34618830c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step90211 : Forces 14 118 13 [1,3,0,0,6,5,0,8,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134534 : Forces 14 118 14 [1,3,12,0,6,5,0,8,0,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step134535 : Forces 14 118 14 [1,3,12,13,6,5,0,8,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step161500 : Forces 14 118 15 [1,3,12,0,6,5,13,8,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step161501 : Forces 14 118 15 [1,3,12,14,6,5,13,8,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step161502 : Forces 14 118 15 [1,3,12,0,6,5,13,8,14,10,0,7,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step161503 : Forces 14 118 15 [1,3,12,0,6,5,13,8,0,10,14,7,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step134536 : Forces 14 118 14 [1,3,12,0,6,5,13,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step161500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161502⟩, True.intro⟩, step161503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134537 : Forces 14 118 14 [1,3,12,0,6,5,0,8,13,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step161504 : Forces 14 118 15 [1,3,12,0,6,5,0,8,0,10,13,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161505 : Forces 14 118 15 [1,3,12,14,6,5,0,8,0,10,13,7,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step161506 : Forces 14 118 15 [1,3,12,0,6,5,14,8,0,10,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step161507 : Forces 14 118 15 [1,3,12,0,6,5,0,8,14,10,13,7,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step134538 : Forces 14 118 14 [1,3,12,0,6,5,0,8,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step161504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161505⟩, True.intro⟩, True.intro⟩, step161506⟩, True.intro⟩, step161507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90212 : Forces 14 118 13 [1,3,12,0,6,5,0,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step134534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134535⟩, True.intro⟩, True.intro⟩, step134536⟩, True.intro⟩, step134537⟩, True.intro⟩, step134538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90213 : Forces 14 118 13 [1,3,0,12,6,5,0,8,0,10,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0x366ad46cb4a0a94730939441c834618830c2),(208,p 0x366ad45ca4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step90214 : Forces 14 118 13 [1,3,0,0,6,5,12,8,0,10,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cb4a0524e292612929134618830c2),(277,p 0x6cd5a8a94940d24318818c2),(556,p 0x6cb5a8a92940b1c318818c2),(555,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step90215 : Forces 14 118 13 [1,3,0,0,6,5,0,8,12,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e614728f34618830c2)] ?_
  decide +kernel

theorem step134539 : Forces 14 118 14 [1,3,0,0,6,5,0,8,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161508 : Forces 14 118 15 [1,3,13,0,6,5,0,8,0,10,12,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161509 : Forces 14 118 15 [1,3,13,14,6,5,0,8,0,10,12,7,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step161510 : Forces 14 118 15 [1,3,13,0,6,5,14,8,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step161511 : Forces 14 118 15 [1,3,13,0,6,5,0,8,14,10,12,7,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step134540 : Forces 14 118 14 [1,3,13,0,6,5,0,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step161508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161509⟩, True.intro⟩, True.intro⟩, step161510⟩, True.intro⟩, step161511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134541 : Forces 14 118 14 [1,3,0,13,6,5,0,8,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step134542 : Forces 14 118 14 [1,3,0,0,6,5,13,8,0,10,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step134543 : Forces 14 118 14 [1,3,0,0,6,5,0,8,13,10,12,7,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90216 : Forces 14 118 13 [1,3,0,0,6,5,0,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step134539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134540⟩, step134541⟩, True.intro⟩, True.intro⟩, step134542⟩, True.intro⟩, step134543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51325 : Forces 14 118 12 [1,3,0,0,6,5,0,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step90211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90212⟩, step90213⟩, True.intro⟩, True.intro⟩, step90214⟩, True.intro⟩, step90215⟩, True.intro⟩, step90216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27740 : Forces 14 118 11 [1,3,0,0,6,5,0,8,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step51325
  decide +kernel

theorem step90217 : Forces 14 118 13 [1,3,0,0,6,5,0,8,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90218 : Forces 14 118 13 [1,3,12,0,6,5,0,8,0,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step90219 : Forces 14 118 13 [1,3,0,12,6,5,0,8,0,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0x1b6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90220 : Forces 14 118 13 [1,3,0,0,6,5,12,8,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step134544 : Forces 14 118 14 [1,3,0,0,6,5,0,8,12,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134545 : Forces 14 118 14 [1,3,13,0,6,5,0,8,12,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134546 : Forces 14 118 14 [1,3,0,13,6,5,0,8,12,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step134547 : Forces 14 118 14 [1,3,0,0,6,5,13,8,12,0,10,7,2] [] Required := by
  refine priced 10006 [(370,p 0x366a92354814a39134618830c2),(186,p 0x1b354916a41134618830c2),(1111,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step161512 : Forces 14 118 15 [1,3,0,0,6,5,0,8,12,13,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161513 : Forces 14 118 15 [1,3,14,0,6,5,0,8,12,13,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161514 : Forces 14 118 15 [1,3,0,14,6,5,0,8,12,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step161515 : Forces 14 118 15 [1,3,0,0,6,5,14,8,12,13,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step134548 : Forces 14 118 14 [1,3,0,0,6,5,0,8,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step161512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161513⟩, step161514⟩, True.intro⟩, True.intro⟩, step161515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90221 : Forces 14 118 13 [1,3,0,0,6,5,0,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step134544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134545⟩, step134546⟩, True.intro⟩, True.intro⟩, step134547⟩, True.intro⟩, True.intro⟩, step134548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134549 : Forces 14 118 14 [1,3,0,0,6,5,0,8,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134550 : Forces 14 118 14 [1,3,13,0,6,5,0,8,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134551 : Forces 14 118 14 [1,3,0,13,6,5,0,8,0,12,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step134552 : Forces 14 118 14 [1,3,0,0,6,5,13,8,0,12,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step161516 : Forces 14 118 15 [1,3,0,0,6,5,0,8,13,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161517 : Forces 14 118 15 [1,3,14,0,6,5,0,8,13,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161518 : Forces 14 118 15 [1,3,0,14,6,5,0,8,13,12,10,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step161519 : Forces 14 118 15 [1,3,0,0,6,5,14,8,13,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step134553 : Forces 14 118 14 [1,3,0,0,6,5,0,8,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step161516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161517⟩, step161518⟩, True.intro⟩, True.intro⟩, step161519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90222 : Forces 14 118 13 [1,3,0,0,6,5,0,8,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step134549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134550⟩, step134551⟩, True.intro⟩, True.intro⟩, step134552⟩, True.intro⟩, step134553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51326 : Forces 14 118 12 [1,3,0,0,6,5,0,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step90217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90218⟩, step90219⟩, True.intro⟩, True.intro⟩, step90220⟩, True.intro⟩, step90221⟩, step90222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27741 : Forces 14 118 11 [1,3,0,0,6,5,0,8,0,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step51326
  decide +kernel

theorem step14551 : Forces 14 118 10 [1,3,0,0,6,5,0,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27736⟩, step27737⟩, True.intro⟩, True.intro⟩, step27738⟩, True.intro⟩, step27739⟩, step27740⟩, step27741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6984 : Forces 14 118 9 [1,3,0,0,6,5,0,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14551
  decide +kernel

theorem step6985 : Forces 14 118 9 [1,3,0,0,6,5,0,0,8,0,0,7,2] [] Required := by
  refine priced 10003 [(333,p 0xdb66a926d524e612728f34618830c2),(334,p 0xdb66a925d524e612728f34618830c2),(666,p 0xdae52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step27742 : Forces 14 118 11 [1,3,0,0,6,5,0,0,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27743 : Forces 14 118 11 [1,3,10,0,6,5,0,0,0,8,0,7,2] [] Required := by
  refine priced 9998 [(256,p 0x6cd5a8daaa92730939478c41862083102),(513,p 0x6cd5a8daa990730839478c41862083102),(3077,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step27744 : Forces 14 118 11 [1,3,0,10,6,5,0,0,0,8,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step27745 : Forces 14 118 11 [1,3,0,0,6,5,10,0,0,8,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a8dae520e290612828f34618830c2),(1,p 0x3662d4553210710830d1c318818c2),(2,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step90223 : Forces 14 118 13 [1,3,0,0,6,5,0,10,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134554 : Forces 14 118 14 [1,3,12,0,6,5,0,10,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step134555 : Forces 14 118 14 [1,3,12,13,6,5,0,10,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step161520 : Forces 14 118 15 [1,3,12,0,6,5,13,10,0,8,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step161521 : Forces 14 118 15 [1,3,12,14,6,5,13,10,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step161522 : Forces 14 118 15 [1,3,12,0,6,5,13,10,14,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step161523 : Forces 14 118 15 [1,3,12,0,6,5,13,10,0,8,14,7,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step134556 : Forces 14 118 14 [1,3,12,0,6,5,13,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step161520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161522⟩, True.intro⟩, step161523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134557 : Forces 14 118 14 [1,3,12,0,6,5,0,10,13,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step161524 : Forces 14 118 15 [1,3,12,0,6,5,0,10,0,8,13,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161525 : Forces 14 118 15 [1,3,12,14,6,5,0,10,0,8,13,7,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step185016 : Forces 14 118 18 [1,3,12,0,6,5,14,10,0,8,13,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step185017 : Forces 14 118 18 [1,3,12,17,6,5,14,10,0,8,13,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step185018 : Forces 14 118 18 [1,3,12,0,6,5,14,10,17,8,13,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step181002 : Forces 14 118 17 [1,3,12,0,6,5,14,10,0,8,13,7,2] [] Required := by
  refine splitGap ?_ step185016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174085 : Forces 14 118 16 [1,3,12,0,6,5,14,10,0,8,13,7,2] [] Required := by
  refine advance 0 3 ?_ step181002
  decide +kernel

theorem step161526 : Forces 14 118 15 [1,3,12,0,6,5,14,10,0,8,13,7,2] [] Required := by
  refine advance 1 3 ?_ step174085
  decide +kernel

theorem step161527 : Forces 14 118 15 [1,3,12,0,6,5,0,10,14,8,13,7,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step134558 : Forces 14 118 14 [1,3,12,0,6,5,0,10,0,8,13,7,2] [] Required := by
  refine splitGap ?_ step161524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161525⟩, True.intro⟩, True.intro⟩, step161526⟩, True.intro⟩, step161527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90224 : Forces 14 118 13 [1,3,12,0,6,5,0,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step134554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134555⟩, True.intro⟩, True.intro⟩, step134556⟩, True.intro⟩, step134557⟩, True.intro⟩, step134558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90225 : Forces 14 118 13 [1,3,0,12,6,5,0,10,0,8,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0x366ad46cb4a0a94730939441c834618830c2),(208,p 0x366ad45ca4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step134559 : Forces 14 118 14 [1,3,0,0,6,5,12,10,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134560 : Forces 14 118 14 [1,3,13,0,6,5,12,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134561 : Forces 14 118 14 [1,3,0,13,6,5,12,10,0,8,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xd9ab51b2d2814938a4984a4a34618830c2),(166,p 0x6cd5a8b94940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step134562 : Forces 14 118 14 [1,3,0,0,6,5,12,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step134563 : Forces 14 118 14 [1,3,0,0,6,5,12,10,0,8,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step90226 : Forces 14 118 13 [1,3,0,0,6,5,12,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step134559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134560⟩, step134561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134562⟩, True.intro⟩, step134563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90227 : Forces 14 118 13 [1,3,0,0,6,5,0,10,12,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e614728f34618830c2)] ?_
  decide +kernel

theorem step134564 : Forces 14 118 14 [1,3,0,0,6,5,0,10,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161528 : Forces 14 118 15 [1,3,13,0,6,5,0,10,0,8,12,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161529 : Forces 14 118 15 [1,3,13,14,6,5,0,10,0,8,12,7,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step161530 : Forces 14 118 15 [1,3,13,0,6,5,14,10,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step174086 : Forces 14 118 16 [1,3,13,0,6,5,0,10,14,8,12,7,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step174087 : Forces 14 118 16 [1,3,13,15,6,5,0,10,14,8,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step174088 : Forces 14 118 16 [1,3,13,0,6,5,15,10,14,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step161531 : Forces 14 118 15 [1,3,13,0,6,5,0,10,14,8,12,7,2] [] Required := by
  refine splitGap ?_ step174086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174087⟩, True.intro⟩, True.intro⟩, step174088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134565 : Forces 14 118 14 [1,3,13,0,6,5,0,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step161528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161529⟩, True.intro⟩, True.intro⟩, step161530⟩, True.intro⟩, step161531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134566 : Forces 14 118 14 [1,3,0,13,6,5,0,10,0,8,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step134567 : Forces 14 118 14 [1,3,0,0,6,5,13,10,0,8,12,7,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd4a0524e292612929134618830c2),(1000,p 0xa92940d24318818c2),(667,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step134568 : Forces 14 118 14 [1,3,0,0,6,5,0,10,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step90228 : Forces 14 118 13 [1,3,0,0,6,5,0,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step134564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134565⟩, step134566⟩, True.intro⟩, True.intro⟩, step134567⟩, True.intro⟩, step134568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51327 : Forces 14 118 12 [1,3,0,0,6,5,0,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step90223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90224⟩, step90225⟩, True.intro⟩, True.intro⟩, step90226⟩, True.intro⟩, step90227⟩, True.intro⟩, step90228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27746 : Forces 14 118 11 [1,3,0,0,6,5,0,10,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step51327
  decide +kernel

theorem step27747 : Forces 14 118 11 [1,3,0,0,6,5,0,0,10,8,0,7,2] [] Required := by
  refine priced 99 [(3,p 0x6cd5a86ad26d528e612728f34618830c2),(4,p 0x6cd5a86ad25d524e612728f34618830c2),(3,p 0x3662d44d11ce60e728b1c318818c2),(1,p 0x365ad44d11ce60e72891c318818c2),(1,p 0x365ad444f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step27748 : Forces 14 118 11 [1,3,0,0,6,5,0,0,0,8,10,7,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14552 : Forces 14 118 10 [1,3,0,0,6,5,0,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step27742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27743⟩, step27744⟩, True.intro⟩, True.intro⟩, step27745⟩, step27746⟩, step27747⟩, True.intro⟩, step27748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6986 : Forces 14 118 9 [1,3,0,0,6,5,0,0,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14552
  decide +kernel

theorem step27749 : Forces 14 118 11 [1,3,0,0,6,5,0,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27750 : Forces 14 118 11 [1,3,10,0,6,5,0,0,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step27751 : Forces 14 118 11 [1,3,0,10,6,5,0,0,0,0,8,7,2] [] Required := by
  refine priced 9997 [(313,p 0x36daea92730839441c834618830c2),(312,p 0x36daea92730839439c834518828c2),(312,p 0x36daa992730839439c834518828c2),(313,p 0xaa689e39cc)] ?_
  decide +kernel

theorem step27752 : Forces 14 118 11 [1,3,0,0,6,5,10,0,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step90229 : Forces 14 118 13 [1,3,0,0,6,5,0,10,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90230 : Forces 14 118 13 [1,3,12,0,6,5,0,10,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90231 : Forces 14 118 13 [1,3,0,12,6,5,0,10,0,0,8,7,2] [] Required := by
  refine priced 10002 [(741,p 0x1b6cb4a0992730939441c834618830c2),(370,p 0xcaa4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step90232 : Forces 14 118 13 [1,3,0,0,6,5,12,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step134569 : Forces 14 118 14 [1,3,0,0,6,5,0,10,12,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134570 : Forces 14 118 14 [1,3,13,0,6,5,0,10,12,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134571 : Forces 14 118 14 [1,3,0,13,6,5,0,10,12,0,8,7,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step134572 : Forces 14 118 14 [1,3,0,0,6,5,13,10,12,0,8,7,2] [] Required := by
  refine priced 10006 [(370,p 0x366a92354814a39134618830c2),(186,p 0x1b354916a41134618830c2),(1111,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step161532 : Forces 14 118 15 [1,3,0,0,6,5,0,10,12,13,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161533 : Forces 14 118 15 [1,3,14,0,6,5,0,10,12,13,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161534 : Forces 14 118 15 [1,3,0,14,6,5,0,10,12,13,8,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step161535 : Forces 14 118 15 [1,3,0,0,6,5,14,10,12,13,8,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step134573 : Forces 14 118 14 [1,3,0,0,6,5,0,10,12,13,8,7,2] [] Required := by
  refine splitGap ?_ step161532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161533⟩, step161534⟩, True.intro⟩, True.intro⟩, step161535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90233 : Forces 14 118 13 [1,3,0,0,6,5,0,10,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step134569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134570⟩, step134571⟩, True.intro⟩, True.intro⟩, step134572⟩, True.intro⟩, True.intro⟩, step134573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90234 : Forces 14 118 13 [1,3,0,0,6,5,0,10,0,12,8,7,2] [] Required := by
  refine priced 4999 [(185,p 0xd96941324e610728f34618830c2),(741,p 0xa9294111ce60e728d1c318818c2),(185,p 0x4c94a078e730b1c318818c2)] ?_
  decide +kernel

theorem step51328 : Forces 14 118 12 [1,3,0,0,6,5,0,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step90229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90230⟩, step90231⟩, True.intro⟩, True.intro⟩, step90232⟩, True.intro⟩, step90233⟩, step90234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27753 : Forces 14 118 11 [1,3,0,0,6,5,0,10,0,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step51328
  decide +kernel

theorem step90235 : Forces 14 118 13 [1,3,0,0,6,5,0,0,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step90236 : Forces 14 118 13 [1,3,12,0,6,5,0,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90237 : Forces 14 118 13 [1,3,0,12,6,5,0,0,10,0,8,7,2] [] Required := by
  refine priced 84 [(5,p 0x1b354932a92730939441c834618830c2),(2,p 0x1b35492a992730839439c834618830c2),(3,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step90238 : Forces 14 118 13 [1,3,0,0,6,5,12,0,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step134574 : Forces 14 118 14 [1,3,0,0,6,5,0,12,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134575 : Forces 14 118 14 [1,3,13,0,6,5,0,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134576 : Forces 14 118 14 [1,3,0,13,6,5,0,12,10,0,8,7,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step134577 : Forces 14 118 14 [1,3,0,0,6,5,13,12,10,0,8,7,2] [] Required := by
  refine priced 10006 [(370,p 0x366a92354814a39134618830c2),(186,p 0x1b354916a41134618830c2),(1111,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step134578 : Forces 14 118 14 [1,3,0,0,6,5,0,12,10,13,8,7,2] [] Required := by
  refine priced 10005 [(556,p 0x1524e612728f34618830c2),(555,p 0x1120e60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step90239 : Forces 14 118 13 [1,3,0,0,6,5,0,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step134574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134575⟩, step134576⟩, True.intro⟩, True.intro⟩, step134577⟩, True.intro⟩, True.intro⟩, step134578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90240 : Forces 14 118 13 [1,3,0,0,6,5,0,0,10,12,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step51329 : Forces 14 118 12 [1,3,0,0,6,5,0,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step90235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90236⟩, step90237⟩, True.intro⟩, True.intro⟩, step90238⟩, step90239⟩, True.intro⟩, step90240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27754 : Forces 14 118 11 [1,3,0,0,6,5,0,0,10,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step51329
  decide +kernel

theorem step27755 : Forces 14 118 11 [1,3,0,0,6,5,0,0,0,10,8,7,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14553 : Forces 14 118 10 [1,3,0,0,6,5,0,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step27749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27750⟩, step27751⟩, True.intro⟩, True.intro⟩, step27752⟩, step27753⟩, step27754⟩, step27755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6987 : Forces 14 118 9 [1,3,0,0,6,5,0,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14553
  decide +kernel

theorem step3092 : Forces 14 118 8 [1,3,0,0,6,5,0,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step6980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6981⟩, step6982⟩, True.intro⟩, True.intro⟩, step6983⟩, step6984⟩, step6985⟩, step6986⟩, step6987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3093 : Forces 14 118 8 [1,3,0,0,0,5,6,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c4a0c44f34518828c2),(2,p 0x6db6d554941c420c3cd24418820c2),(2,p 0x36daa9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3094 : Forces 14 118 8 [1,3,7,0,0,5,6,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step3095 : Forces 14 118 8 [1,3,0,7,0,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step3096 : Forces 14 118 8 [1,3,0,0,7,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x36db6db65a0e29061482913c718838c2),(80,p 0x36db6dae5a0e29061282913c718838c2),(81,p 0x36db6dae520e25061282913c618830c2),(242,p 0x1b6d7553210710830b1c318818c2),(726,p 0xdb6baa890838b1c318818c2),(242,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step3097 : Forces 14 118 8 [1,3,0,0,0,5,6,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step6988 : Forces 14 118 9 [1,3,0,0,0,5,6,0,7,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c4a0c44f34518828c2),(2,p 0x36db6529254941c420c3cd24418820c2),(2,p 0x6db294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6989 : Forces 14 118 9 [1,3,8,0,0,5,6,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step6990 : Forces 14 118 9 [1,3,0,8,0,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step6991 : Forces 14 118 9 [1,3,0,0,8,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 50 [(1,p 0x1b6db3549325a0e29061482913c718838c2),(1,p 0x1b6db35492e520e290612828f3c618830c2),(1,p 0x1b6db35492e520e250610828f34518828c2),(4,p 0x6db5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step6992 : Forces 14 118 9 [1,3,0,0,0,5,6,8,7,0,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x1b6db35491aa40a51c528c4d13c618830c2),(97,p 0x1b6db35491aa40a51c528c4d134618830c2),(97,p 0x1b6db35491aa40a51c528c4cf34618830c2),(65,p 0x1b6db354916a40a51c528c4cf34618830c2),(97,p 0x6db6cd524529044f34618830c2),(420,p 0x6db6cb52452903cd24418820c2),(195,p 0x6db6ca52452903cd24418820c2),(64,p 0x36db652923cd24418818c2),(292,p 0xdb652943491c318818c2),(873,p 0x6318)] ?_
  decide +kernel

theorem step6993 : Forces 14 118 9 [1,3,0,0,0,5,6,0,7,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd5a86ad25ca41c520c4cf34518828c2),(1,p 0x1b6cd5a86ad254a41c4a0c3cf2c418820c2),(1,p 0x365ad62c91c318818c2)] ?_
  decide +kernel

theorem step14554 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14555 : Forces 14 118 10 [1,3,9,0,0,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 10000 [(263,p 0xd9ac59b35492e5a0e29062678e41862083102),(1119,p 0xd9ac5992d49264a0e21061e58841842082102),(131,p 0x6cd62cb94a49321071e2108),(592,p 0x6cc62c529421081a2108)] ?_
  decide +kernel

theorem step14556 : Forces 14 118 10 [1,3,0,9,0,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14557 : Forces 14 118 10 [1,3,0,0,9,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step14558 : Forces 14 118 10 [1,3,0,0,0,5,6,9,7,0,8,0,2] [] Required := by
  refine priced 10003 [(65,p 0xd9ac59b35491aa40a51c528c4d13c618830c2),(97,p 0xd9ac59b35491aa40a51c528c4d134618830c2),(97,p 0xd9ac59b35491aa40a51c528c4cf34618830c2),(65,p 0xd9ac59b354916a40a51c528c4cf34618830c2),(97,p 0x366b166cd524529044f34618830c2),(420,p 0x366b166cb52452903cd24418820c2),(195,p 0x366b166ca52452903cd24418820c2),(64,p 0x1b358b3652923cd24418818c2),(292,p 0x6cd62c52943491c318818c2),(873,p 0x6318)] ?_
  decide +kernel

theorem step14559 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14560 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,0,8,9,2] [] Required := by
  refine collision 5 7 11 13 11 ?_
  decide +kernel

theorem step6994 : Forces 14 118 9 [1,3,0,0,0,5,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step14554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14555⟩, step14556⟩, step14557⟩, True.intro⟩, True.intro⟩, step14558⟩, True.intro⟩, step14559⟩, True.intro⟩, step14560⟩, True.intro⟩
  decide +kernel

theorem step14561 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step14562 : Forces 14 118 10 [1,3,9,0,0,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 10001 [(196,p 0x6db35492e520e29062678e41872083902),(1177,p 0x6d72949264a0e21061e58841842082102),(980,p 0x2e529421081a2108),(784,p 0x5ca5284210),(1569,p 0x2e5294),(784,p 0x5294)] ?_
  decide +kernel

theorem step14563 : Forces 14 118 10 [1,3,0,9,0,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14564 : Forces 14 118 10 [1,3,0,0,9,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 10002 [(444,p 0x6db35492e520e290612828f3c618830c2),(223,p 0x6db35492e520e290612828f34518828c2),(666,p 0x1b5ca524990838b1c318818c2),(667,p 0x5ad6)] ?_
  decide +kernel

theorem step14565 : Forces 14 118 10 [1,3,0,0,0,5,6,9,7,0,0,8,2] [] Required := by
  refine priced 10006 [(144,p 0x6db35491aa40d51c528c4d134518828c2),(360,p 0x6db354918a40a51c528c4cf34518828c2),(72,p 0x36d9aa48a520528e44f2c518828c2),(1007,p 0xdaa529234b24318818c2),(72,p 0xdaa52922c924318818c2)] ?_
  decide +kernel

theorem step14566 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a86ad254a41c520c44f34518828c2),(351,p 0x6cd5a86ad254a41c4a0c44f2c418820c2),(351,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(351,p 0xb5ac42103491c318818c2),(175,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step90241 : Forces 14 118 13 [1,3,0,0,0,5,6,0,7,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step90242 : Forces 14 118 13 [1,3,12,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step90243 : Forces 14 118 13 [1,3,0,12,0,5,6,0,7,0,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step90244 : Forces 14 118 13 [1,3,0,0,12,5,6,0,7,0,9,8,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step90245 : Forces 14 118 13 [1,3,0,0,0,5,6,12,7,0,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step90246 : Forces 14 118 13 [1,3,0,0,0,5,6,0,7,12,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51330 : Forces 14 118 12 [1,3,0,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step90241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90242⟩, step90243⟩, step90244⟩, True.intro⟩, True.intro⟩, step90245⟩, True.intro⟩, step90246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27756 : Forces 14 118 11 [1,3,0,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step51330
  decide +kernel

theorem step14567 : Forces 14 118 10 [1,3,0,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step27756
  decide +kernel

theorem step6995 : Forces 14 118 9 [1,3,0,0,0,5,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step14561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14562⟩, step14563⟩, step14564⟩, True.intro⟩, True.intro⟩, step14565⟩, True.intro⟩, step14566⟩, step14567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3098 : Forces 14 118 8 [1,3,0,0,0,5,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step6988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6989⟩, step6990⟩, step6991⟩, True.intro⟩, True.intro⟩, step6992⟩, True.intro⟩, step6993⟩, step6994⟩, step6995⟩, True.intro⟩
  decide +kernel

end Pure14L118
