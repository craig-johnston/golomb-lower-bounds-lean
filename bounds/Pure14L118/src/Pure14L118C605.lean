import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18355 : Forces 14 118 10 [1,4,0,0,0,3,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34530 : Forces 14 118 11 [1,4,9,0,0,3,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34531 : Forces 14 118 11 [1,4,9,10,0,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(230,p 0x6cd5a8daea9473111ca40c51862883142),(115,p 0x6cd5a8baa990730f18a40c51862883142),(1034,p 0xd9ab51555320e61e3148),(115,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step34532 : Forces 14 118 11 [1,4,9,0,10,3,0,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step34533 : Forces 14 118 11 [1,4,9,0,0,3,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step65906 : Forces 14 118 12 [1,4,9,0,0,3,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65907 : Forces 14 118 12 [1,4,9,11,0,3,0,10,0,7,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65908 : Forces 14 118 12 [1,4,9,0,11,3,0,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65909 : Forces 14 118 12 [1,4,9,0,0,3,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112664 : Forces 14 118 13 [1,4,9,0,0,3,0,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112665 : Forces 14 118 13 [1,4,9,12,0,3,0,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step112666 : Forces 14 118 13 [1,4,9,0,12,3,0,10,11,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48c5a0a94730939478c41862083102),(715,p 0x5ad63c73982108),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step183218 : Forces 14 118 17 [1,4,9,0,0,3,12,10,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step183219 : Forces 14 118 17 [1,4,9,16,0,3,12,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step183220 : Forces 14 118 17 [1,4,9,0,16,3,12,10,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step183221 : Forces 14 118 17 [1,4,9,0,0,3,12,10,11,7,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step177595 : Forces 14 118 16 [1,4,9,0,0,3,12,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step183218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183219⟩, step183220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168062 : Forces 14 118 15 [1,4,9,0,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step177595
  decide +kernel

theorem step150286 : Forces 14 118 14 [1,4,9,0,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168062
  decide +kernel

theorem step112667 : Forces 14 118 13 [1,4,9,0,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150286
  decide +kernel

theorem step112668 : Forces 14 118 13 [1,4,9,0,0,3,0,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step65910 : Forces 14 118 12 [1,4,9,0,0,3,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step112664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112665⟩, step112666⟩, True.intro⟩, step112667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65911 : Forces 14 118 12 [1,4,9,0,0,3,0,10,0,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34534 : Forces 14 118 11 [1,4,9,0,0,3,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65907⟩, step65908⟩, True.intro⟩, step65909⟩, True.intro⟩, step65910⟩, True.intro⟩, step65911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65912 : Forces 14 118 12 [1,4,9,0,0,3,0,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step65913 : Forces 14 118 12 [1,4,9,11,0,3,0,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(519,p 0x366ad435692ea9473111ca40c51862883142),(130,p 0x6cd5a86ad255324e61e3148),(390,p 0x6cd5a85ad255324e61e3148),(130,p 0x6cd5a85ad255120e61e3148)] ?_
  decide +kernel

theorem step65914 : Forces 14 118 12 [1,4,9,0,11,3,0,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65915 : Forces 14 118 12 [1,4,9,0,0,3,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112669 : Forces 14 118 13 [1,4,9,0,0,3,0,11,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112670 : Forces 14 118 13 [1,4,9,12,0,3,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step112671 : Forces 14 118 13 [1,4,9,0,12,3,0,11,10,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48c5a0a94730939478c41862083102),(715,p 0x5ad63c73982108),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step112672 : Forces 14 118 13 [1,4,9,0,0,3,12,11,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step112673 : Forces 14 118 13 [1,4,9,0,0,3,0,11,10,7,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step65916 : Forces 14 118 12 [1,4,9,0,0,3,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step112669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112670⟩, step112671⟩, True.intro⟩, step112672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65917 : Forces 14 118 12 [1,4,9,0,0,3,0,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34535 : Forces 14 118 11 [1,4,9,0,0,3,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step65912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65913⟩, step65914⟩, True.intro⟩, step65915⟩, step65916⟩, True.intro⟩, True.intro⟩, step65917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34536 : Forces 14 118 11 [1,4,9,0,0,3,0,0,0,7,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x175511ce61e58841842082102),(1,p 0x5513c73987922106),(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step18356 : Forces 14 118 10 [1,4,9,0,0,3,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step34530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34531⟩, step34532⟩, True.intro⟩, step34533⟩, step34534⟩, step34535⟩, True.intro⟩, step34536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18357 : Forces 14 118 10 [1,4,0,9,0,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b5d528e622414834618830c2),(833,p 0xd9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step34537 : Forces 14 118 11 [1,4,0,0,9,3,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step34538 : Forces 14 118 11 [1,4,10,0,9,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0x6cd5a8daea92730839478c41862083102),(294,p 0x6cd5a8baa890730739468841842082102),(589,p 0x5ad64d13c73982108),(1470,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step34539 : Forces 14 118 11 [1,4,0,10,9,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(263,p 0x6cd5a8db6a94730939441c834618830c2),(263,p 0x6cd5a8daea92730839441c834618830c2),(263,p 0x6cd5a8daa992730839439c834518828c2),(264,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step34540 : Forces 14 118 11 [1,4,0,0,9,3,10,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(617,p 0x6cd5a8dae520e290612828f34618830c2),(371,p 0x366ad4553210710830d24318818c2),(123,p 0x3662d4553210710830b1c318818c2),(124,p 0x365ad455121071083091c318818c2),(123,p 0x1b2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step65918 : Forces 14 118 12 [1,4,0,0,9,3,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150287 : Forces 14 118 14 [1,4,11,0,9,3,0,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150288 : Forces 14 118 14 [1,4,11,13,9,3,0,10,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150289 : Forces 14 118 14 [1,4,11,0,9,3,13,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step150290 : Forces 14 118 14 [1,4,11,0,9,3,0,10,13,7,0,6,2] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a0a94730939478c41862083102),(188,p 0x365ad44473982108),(189,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step150291 : Forces 14 118 14 [1,4,11,0,9,3,0,10,0,7,13,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x5ca4a0890730739468841842082102),(1428,p 0x52523c73982108)] ?_
  decide +kernel

theorem step112674 : Forces 14 118 13 [1,4,11,0,9,3,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step150287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150288⟩, True.intro⟩, True.intro⟩, step150289⟩, True.intro⟩, step150290⟩, True.intro⟩, step150291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65919 : Forces 14 118 12 [1,4,11,0,9,3,0,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step112674
  decide +kernel

theorem step65920 : Forces 14 118 12 [1,4,0,11,9,3,0,10,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939441c834618830c2),(3,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step65921 : Forces 14 118 12 [1,4,0,0,9,3,11,10,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46cb4a0524e292612929134618830c2),(1,p 0x6cd5a8a94940d24318818c2),(1,p 0x6cb5a8a92940b1c318818c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step65922 : Forces 14 118 12 [1,4,0,0,9,3,0,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(370,p 0x366ad435691ab41528e612728f34618830c2),(371,p 0x366ad4356916b41528e612728f34618830c2),(370,p 0xd96b50f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step65923 : Forces 14 118 12 [1,4,0,0,9,3,0,10,0,7,11,6,2] [] Required := by
  refine priced 10001 [(220,p 0xd9a941528e612728f34618830c2),(659,p 0xb94941120e60e728d24418820c2),(769,p 0xa94941120e60e728d24318818c2),(110,p 0x5494a078e73091c318818c2)] ?_
  decide +kernel

theorem step34541 : Forces 14 118 11 [1,4,0,0,9,3,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65919⟩, step65920⟩, True.intro⟩, True.intro⟩, step65921⟩, True.intro⟩, step65922⟩, True.intro⟩, step65923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34542 : Forces 14 118 11 [1,4,0,0,9,3,0,0,10,7,0,6,2] [] Required := by
  refine priced 10004 [(345,p 0x6cd5a86ad26d528e612728f34618830c2),(345,p 0x6cd5a86ad25d528e612728f34618830c2),(115,p 0x6cd5a86ad255320e60e728d24418820c2),(344,p 0x365ad444f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step34543 : Forces 14 118 11 [1,4,0,0,9,3,0,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x1955120e60e728d24418820c2),(667,p 0x154d120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step18358 : Forces 14 118 10 [1,4,0,0,9,3,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step34537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34538⟩, step34539⟩, True.intro⟩, True.intro⟩, step34540⟩, step34541⟩, step34542⟩, True.intro⟩, step34543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34544 : Forces 14 118 11 [1,4,0,0,0,3,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step65924 : Forces 14 118 12 [1,4,10,0,0,3,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step65925 : Forces 14 118 12 [1,4,10,11,0,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step65926 : Forces 14 118 12 [1,4,10,0,11,3,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150292 : Forces 14 118 14 [1,4,10,0,0,3,9,11,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step150293 : Forces 14 118 14 [1,4,10,13,0,3,9,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step150294 : Forces 14 118 14 [1,4,10,0,13,3,9,11,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x16b5894a42108),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step150295 : Forces 14 118 14 [1,4,10,0,0,3,9,11,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150296 : Forces 14 118 14 [1,4,10,0,0,3,9,11,0,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step112675 : Forces 14 118 13 [1,4,10,0,0,3,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step150292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150293⟩, step150294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150295⟩, True.intro⟩, step150296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65927 : Forces 14 118 12 [1,4,10,0,0,3,9,11,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112675
  decide +kernel

theorem step65928 : Forces 14 118 12 [1,4,10,0,0,3,9,0,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step65929 : Forces 14 118 12 [1,4,10,0,0,3,9,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdaa4a0e21061e78841842082102),(1429,p 0x2a99083884187962106)] ?_
  decide +kernel

theorem step34545 : Forces 14 118 11 [1,4,10,0,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65925⟩, step65926⟩, True.intro⟩, True.intro⟩, step65927⟩, step65928⟩, True.intro⟩, step65929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65930 : Forces 14 118 12 [1,4,0,10,0,3,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step65931 : Forces 14 118 12 [1,4,11,10,0,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step65932 : Forces 14 118 12 [1,4,0,10,11,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36b94838a4184a0a34618830c2),(588,p 0xd9ab5154c841c420c24318818c2),(589,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step65933 : Forces 14 118 12 [1,4,0,10,0,3,9,11,0,7,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x366ad46cb4a0524e292626414834618830c2),(371,p 0x366ad45ca4a0524e252622394824418820c2),(925,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step65934 : Forces 14 118 12 [1,4,0,10,0,3,9,0,11,7,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step65935 : Forces 14 118 12 [1,4,0,10,0,3,9,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdaa4a0e21061e394824418820c2),(1429,p 0xaa6420e21061e294824318818c2)] ?_
  decide +kernel

theorem step34546 : Forces 14 118 11 [1,4,0,10,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65931⟩, True.intro⟩, step65932⟩, True.intro⟩, True.intro⟩, step65933⟩, step65934⟩, True.intro⟩, step65935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65936 : Forces 14 118 12 [1,4,0,0,10,3,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step65937 : Forces 14 118 12 [1,4,11,0,10,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x366ad46d7290714830941478c41862083102),(588,p 0x6cd5a8aa6420e21061a2106),(589,p 0x2d6b264210)] ?_
  decide +kernel

theorem step65938 : Forces 14 118 12 [1,4,0,11,10,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36b94838a4184a0a34618830c2),(588,p 0xd9ab5154c841c420c24318818c2),(589,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step65939 : Forces 14 118 12 [1,4,0,0,10,3,9,11,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46cb4a0524e292612929134618830c2),(1,p 0x6cd5a8a94940d24318818c2),(1,p 0x6cb5a8a92940b1c318818c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step65940 : Forces 14 118 12 [1,4,0,0,10,3,9,0,11,7,0,6,2] [] Required := by
  refine priced 10001 [(598,p 0x366ad435692e520e290612828f34618830c2),(257,p 0x366ad435692a520e250610828f24418820c2),(42,p 0x6cb5a899083891c318818c2),(385,p 0x1b2d6a1084091c318818c2)] ?_
  decide +kernel

theorem step65941 : Forces 14 118 12 [1,4,0,0,10,3,9,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6d5250710830f24418820c2),(1429,p 0x553210710830b24318818c2)] ?_
  decide +kernel

theorem step34547 : Forces 14 118 11 [1,4,0,0,10,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65937⟩, step65938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65939⟩, step65940⟩, True.intro⟩, step65941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34548 : Forces 14 118 11 [1,4,0,0,0,3,9,10,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step65942 : Forces 14 118 12 [1,4,0,0,0,3,9,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150297 : Forces 14 118 14 [1,4,11,0,0,3,9,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step150298 : Forces 14 118 14 [1,4,11,13,0,3,9,0,10,7,0,6,2] [] Required := by
  refine priced 41 [(2,p 0x1b356a1ab49729071483111ca40c51862883142),(1,p 0x366ad42d692a4a0e25061e3148),(2,p 0x366ad42d692a4a0e21061e3148)] ?_
  decide +kernel

theorem step150299 : Forces 14 118 14 [1,4,11,0,13,3,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step150300 : Forces 14 118 14 [1,4,11,0,0,3,9,13,10,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step150301 : Forces 14 118 14 [1,4,11,0,0,3,9,0,10,7,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e25061e68841842082102),(2,p 0x21081a2108)] ?_
  decide +kernel

theorem step112676 : Forces 14 118 13 [1,4,11,0,0,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step150297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150298⟩, step150299⟩, True.intro⟩, True.intro⟩, step150300⟩, True.intro⟩, True.intro⟩, step150301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65943 : Forces 14 118 12 [1,4,11,0,0,3,9,0,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112676
  decide +kernel

theorem step65944 : Forces 14 118 12 [1,4,0,11,0,3,9,0,10,7,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step150302 : Forces 14 118 14 [1,4,0,0,11,3,9,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step150303 : Forces 14 118 14 [1,4,13,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150304 : Forces 14 118 14 [1,4,0,13,11,3,9,0,10,7,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x1b356a1ab497290714830941442083c618830c2),(384,p 0xd9ab50d5a4a928389418420a2c418820c2),(385,p 0x6cd5a85ad24c941c420c24418820c2)] ?_
  decide +kernel

theorem step150305 : Forces 14 118 14 [1,4,0,0,11,3,9,13,10,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step150306 : Forces 14 118 14 [1,4,0,0,11,3,9,0,10,7,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x15250710830d24418820c2)] ?_
  decide +kernel

theorem step112677 : Forces 14 118 13 [1,4,0,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step150302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150303⟩, step150304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150305⟩, True.intro⟩, True.intro⟩, step150306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65945 : Forces 14 118 12 [1,4,0,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112677
  decide +kernel

theorem step65946 : Forces 14 118 12 [1,4,0,0,0,3,9,11,10,7,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xd9ab50d5a45ad044f34518828c2),(357,p 0x6cd5a862d244d24418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step65947 : Forces 14 118 12 [1,4,0,0,0,3,9,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34549 : Forces 14 118 11 [1,4,0,0,0,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step65942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65943⟩, step65944⟩, step65945⟩, True.intro⟩, True.intro⟩, step65946⟩, True.intro⟩, True.intro⟩, step65947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34550 : Forces 14 118 11 [1,4,0,0,0,3,9,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(550,p 0x1b54941c4a0c44f24418820c2),(240,p 0x1754941c420c3cd24418820c2),(413,p 0x1554941c420c3cd24418820c2),(172,p 0x154c841c420c3cd24418820c2),(68,p 0x1544841c420c3cd24418820c2),(172,p 0x1544841c420c3cd1c318818c2),(275,p 0x2a42103c91c318818c2)] ?_
  decide +kernel

theorem step18359 : Forces 14 118 10 [1,4,0,0,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step34544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34545⟩, step34546⟩, step34547⟩, True.intro⟩, True.intro⟩, step34548⟩, step34549⟩, True.intro⟩, step34550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34551 : Forces 14 118 11 [1,4,0,0,0,3,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step65948 : Forces 14 118 12 [1,4,10,0,0,3,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65949 : Forces 14 118 12 [1,4,10,11,0,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65950 : Forces 14 118 12 [1,4,10,0,11,3,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65951 : Forces 14 118 12 [1,4,10,0,0,3,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step112678 : Forces 14 118 13 [1,4,10,0,0,3,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112679 : Forces 14 118 13 [1,4,10,12,0,3,0,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step112680 : Forces 14 118 13 [1,4,10,0,12,3,0,9,11,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112681 : Forces 14 118 13 [1,4,10,0,0,3,12,9,11,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step112682 : Forces 14 118 13 [1,4,10,0,0,3,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step65952 : Forces 14 118 12 [1,4,10,0,0,3,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step112678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112679⟩, step112680⟩, True.intro⟩, step112681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65953 : Forces 14 118 12 [1,4,10,0,0,3,0,9,0,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34552 : Forces 14 118 11 [1,4,10,0,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65949⟩, step65950⟩, True.intro⟩, step65951⟩, True.intro⟩, step65952⟩, True.intro⟩, step65953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34553 : Forces 14 118 11 [1,4,0,10,0,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step65954 : Forces 14 118 12 [1,4,0,0,10,3,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112683 : Forces 14 118 13 [1,4,11,0,10,3,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112684 : Forces 14 118 13 [1,4,11,12,10,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112685 : Forces 14 118 13 [1,4,11,0,10,3,12,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112686 : Forces 14 118 13 [1,4,11,0,10,3,0,9,12,7,0,6,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step112687 : Forces 14 118 13 [1,4,11,0,10,3,0,9,0,7,12,6,2] [] Required := by
  refine priced 20 [(3,p 0x5ca4a0890730739468841842082102),(1,p 0x2a4a504473982108),(1,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step65955 : Forces 14 118 12 [1,4,11,0,10,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step112683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112684⟩, True.intro⟩, True.intro⟩, step112685⟩, True.intro⟩, step112686⟩, True.intro⟩, step112687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65956 : Forces 14 118 12 [1,4,0,11,10,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939441c834618830c2),(3,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step65957 : Forces 14 118 12 [1,4,0,0,10,3,11,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x366ad46cb4a0524e292612929134618830c2),(435,p 0xd9ab515292812938d24418820c2),(217,p 0x6cd5a8a94940d24318818c2),(435,p 0x6cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step65958 : Forces 14 118 12 [1,4,0,0,10,3,0,9,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step65959 : Forces 14 118 12 [1,4,0,0,10,3,0,9,0,7,11,6,2] [] Required := by
  refine priced 10001 [(220,p 0xd9a941528e612728f34618830c2),(659,p 0xb94941120e60e728d24418820c2),(769,p 0xa94941120e60e728d24318818c2),(110,p 0x5494a078e73091c318818c2)] ?_
  decide +kernel

theorem step34554 : Forces 14 118 11 [1,4,0,0,10,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step65954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65955⟩, step65956⟩, True.intro⟩, True.intro⟩, step65957⟩, True.intro⟩, step65958⟩, True.intro⟩, step65959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34555 : Forces 14 118 11 [1,4,0,0,0,3,10,9,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step34556 : Forces 14 118 11 [1,4,0,0,0,3,0,9,10,7,0,6,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34557 : Forces 14 118 11 [1,4,0,0,0,3,0,9,0,7,10,6,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18360 : Forces 14 118 10 [1,4,0,0,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step34551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34552⟩, step34553⟩, step34554⟩, True.intro⟩, step34555⟩, True.intro⟩, step34556⟩, True.intro⟩, step34557⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
