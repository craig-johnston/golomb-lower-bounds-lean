import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12613 : Forces 14 118 10 [1,5,0,0,0,2,0,0,0,8,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23649 : Forces 14 118 11 [1,5,9,0,0,2,0,0,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step23650 : Forces 14 118 11 [1,5,9,10,0,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94731320a40c51862883142),(161,p 0x6cd5a8daea94731120a40c51862883142),(161,p 0x6cd5a8daea9273111ca40c51862883142),(645,p 0xd9ab51755320e61e3148),(162,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step23651 : Forces 14 118 11 [1,5,9,0,10,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0x6cd5a8daa992730839478c41862083102),(1026,p 0x316b2689e39cc),(1026,p 0xb5ac9a239ce),(1025,p 0x264210)] ?_
  decide +kernel

theorem step23652 : Forces 14 118 11 [1,5,9,0,0,2,10,0,0,8,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa4a0e21061e68841842082102),(1428,p 0x16b59521081a2108)] ?_
  decide +kernel

theorem step44333 : Forces 14 118 12 [1,5,9,0,0,2,0,10,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44334 : Forces 14 118 12 [1,5,9,11,0,2,0,10,0,8,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step44335 : Forces 14 118 12 [1,5,9,0,11,2,0,10,0,8,0,4,3] [] Required := by
  refine priced 10004 [(179,p 0x366ad46cd4a0a94730939478c41862083102),(357,p 0x366ad46cc4a0a94730939478c41862083102),(357,p 0x366ad454a4a0890730739468841842082102),(893,p 0xc5ac4a523c73982108)] ?_
  decide +kernel

theorem step44336 : Forces 14 118 12 [1,5,9,0,0,2,11,10,0,8,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x366ad454a4a04a4e25261e68841842082102),(1428,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step44337 : Forces 14 118 12 [1,5,9,0,0,2,0,10,11,8,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44338 : Forces 14 118 12 [1,5,9,0,0,2,0,10,0,8,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23653 : Forces 14 118 11 [1,5,9,0,0,2,0,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44334⟩, step44335⟩, True.intro⟩, step44336⟩, True.intro⟩, step44337⟩, True.intro⟩, step44338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23654 : Forces 14 118 11 [1,5,9,0,0,2,0,0,10,8,0,4,3] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a86ad265528e62678c41862083102),(257,p 0x6cd5a86ad25d528e62278c41862083102),(513,p 0x6cd5a862d255324e61e68841842082102),(256,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step23655 : Forces 14 118 11 [1,5,9,0,0,2,0,0,0,8,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12614 : Forces 14 118 10 [1,5,9,0,0,2,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23650⟩, step23651⟩, True.intro⟩, step23652⟩, step23653⟩, step23654⟩, True.intro⟩, step23655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12615 : Forces 14 118 10 [1,5,0,9,0,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step12616 : Forces 14 118 10 [1,5,0,0,9,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 10001 [(196,p 0xd9ab51b6d528e61272913c618830c2),(21,p 0xd9ab51b6d528e612728f3c618830c2),(283,p 0xd9ab51b6d528e612728f34618830c2),(22,p 0xd9ab51b5d528e612728f34618830c2),(65,p 0xd9ab51b5d324e610728f34618830c2),(391,p 0xd9ab5154d120e60e728d24318818c2),(392,p 0xc5ac9a278e73091c318818c2)] ?_
  decide +kernel

theorem step23656 : Forces 14 118 11 [1,5,0,0,0,2,9,0,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step23657 : Forces 14 118 11 [1,5,10,0,0,2,9,0,0,8,0,4,3] [] Required := by
  refine priced 9999 [(208,p 0x6cd5a8daa520e29062278c41862083102),(625,p 0x6cd5a8baa4a0e25061e68841842082102),(417,p 0x6cd5a8aaa4a0e21061e68841842082102),(208,p 0x18b59521081a2108),(834,p 0x16b59321081a2108)] ?_
  decide +kernel

theorem step23658 : Forces 14 118 11 [1,5,0,10,0,2,9,0,0,8,0,4,3] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6520e290626414834618830c2),(161,p 0x6cd5a8dae520e290622414834618830c2),(161,p 0x6cd5a8dae520e250622394834618830c2),(645,p 0x6cd5a8baa4a0e21061e314824418820c2),(162,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23659 : Forces 14 118 11 [1,5,0,0,10,2,9,0,0,8,0,4,3] [] Required := by
  refine priced 10003 [(333,p 0x6cd5a8dae520e290612828f34618830c2),(334,p 0x6cd5a8dae520e250610828f34618830c2),(666,p 0x3662d4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step23660 : Forces 14 118 11 [1,5,0,0,0,2,9,10,0,8,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23661 : Forces 14 118 11 [1,5,0,0,0,2,9,0,10,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step23662 : Forces 14 118 11 [1,5,0,0,0,2,9,0,0,8,10,4,3] [] Required := by
  refine priced 10001 [(556,p 0x1954941c420c3cd24418820c2),(555,p 0x174c841c420c3cd24418820c2),(556,p 0x174c841c420c3cb1c318818c2),(555,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step12617 : Forces 14 118 10 [1,5,0,0,0,2,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23657⟩, step23658⟩, step23659⟩, True.intro⟩, True.intro⟩, step23660⟩, step23661⟩, True.intro⟩, step23662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23663 : Forces 14 118 11 [1,5,0,0,0,2,0,9,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step44339 : Forces 14 118 12 [1,5,10,0,0,2,0,9,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44340 : Forces 14 118 12 [1,5,10,11,0,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 10002 [(294,p 0x366ad46cb4a0a9473111ca40c51862883142),(294,p 0xd9ab51529282641cc3c62902946),(588,p 0x6cd5a8a94941320e61e3148),(295,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step83217 : Forces 14 118 13 [1,5,10,0,11,2,0,9,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83218 : Forces 14 118 13 [1,5,10,12,11,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83219 : Forces 14 118 13 [1,5,10,0,11,2,12,9,0,8,0,4,3] [] Required := by
  refine priced 10002 [(323,p 0x1b356a366250292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step83220 : Forces 14 118 13 [1,5,10,0,11,2,0,9,12,8,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83221 : Forces 14 118 13 [1,5,10,0,11,2,0,9,0,8,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44341 : Forces 14 118 12 [1,5,10,0,11,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83218⟩, True.intro⟩, True.intro⟩, step83219⟩, True.intro⟩, step83220⟩, True.intro⟩, step83221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44342 : Forces 14 118 12 [1,5,10,0,0,2,11,9,0,8,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x366ad454a4a04a4e25261e68841842082102),(1428,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step44343 : Forces 14 118 12 [1,5,10,0,0,2,0,9,11,8,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44344 : Forces 14 118 12 [1,5,10,0,0,2,0,9,0,8,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23664 : Forces 14 118 11 [1,5,10,0,0,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44340⟩, step44341⟩, True.intro⟩, step44342⟩, True.intro⟩, step44343⟩, True.intro⟩, step44344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23665 : Forces 14 118 11 [1,5,0,10,0,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 10003 [(108,p 0x6cd5a8d9a941528e626414834618830c2),(161,p 0x6cd5a8d96941528e622414834618830c2),(161,p 0x6cd5a8d96941524e622394834618830c2),(645,p 0x6cd5a8b94941320e61e314824418820c2),(162,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step23666 : Forces 14 118 11 [1,5,0,0,10,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 10005 [(556,p 0x6cd5a8d9a941528e612729134618830c2),(555,p 0x6cd5a8a92941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step23667 : Forces 14 118 11 [1,5,0,0,0,2,10,9,0,8,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23668 : Forces 14 118 11 [1,5,0,0,0,2,0,9,10,8,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23669 : Forces 14 118 11 [1,5,0,0,0,2,0,9,0,8,10,4,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12618 : Forces 14 118 10 [1,5,0,0,0,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23664⟩, step23665⟩, step23666⟩, True.intro⟩, step23667⟩, True.intro⟩, step23668⟩, True.intro⟩, step23669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12619 : Forces 14 118 10 [1,5,0,0,0,2,0,0,9,8,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50d5a4aaa51cc44f34418820c2),(1,p 0xd9ab50d5a4aa649cc3cd24418820c2),(1,p 0xc5ac89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step12620 : Forces 14 118 10 [1,5,0,0,0,2,0,0,0,8,9,4,3] [] Required := by
  refine priced 10000 [(278,p 0x36ba641cc3cd24418820c2),(139,p 0x36ba241cc3cd24418820c2),(277,p 0x2eaa241cc3cd24418820c2),(139,p 0x2e9a241cc3cd24418820c2),(834,p 0x2e9a241cc3cd24318818c2),(277,p 0x2a9a241cc34d24318818c2),(139,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step5943 : Forces 14 118 9 [1,5,0,0,0,2,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step12613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12614⟩, step12615⟩, step12616⟩, True.intro⟩, step12617⟩, step12618⟩, step12619⟩, True.intro⟩, step12620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12621 : Forces 14 118 10 [1,5,0,0,0,2,0,0,0,0,8,4,3] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12622 : Forces 14 118 10 [1,5,9,0,0,2,0,0,0,0,8,4,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step23670 : Forces 14 118 11 [1,5,0,9,0,2,0,0,0,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step23671 : Forces 14 118 11 [1,5,10,9,0,2,0,0,0,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step23672 : Forces 14 118 11 [1,5,0,9,10,2,0,0,0,0,8,4,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step23673 : Forces 14 118 11 [1,5,0,9,0,2,10,0,0,0,8,4,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step44345 : Forces 14 118 12 [1,5,0,9,0,2,0,10,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44346 : Forces 14 118 12 [1,5,11,9,0,2,0,10,0,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x36a94941320e61e3148),(1,p 0x32a9294111ce61a3148),(1,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step44347 : Forces 14 118 12 [1,5,0,9,11,2,0,10,0,0,8,4,3] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44348 : Forces 14 118 12 [1,5,0,9,0,2,11,10,0,0,8,4,3] [] Required := by
  refine priced 10002 [(1667,p 0xdaa525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step131066 : Forces 14 118 14 [1,5,0,9,0,2,0,10,11,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131067 : Forces 14 118 14 [1,5,13,9,0,2,0,10,11,0,8,4,3] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step131068 : Forces 14 118 14 [1,5,0,9,13,2,0,10,11,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131069 : Forces 14 118 14 [1,5,0,9,0,2,13,10,11,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131070 : Forces 14 118 14 [1,5,0,9,0,2,0,10,11,13,8,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step83222 : Forces 14 118 13 [1,5,0,9,0,2,0,10,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step131066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131067⟩, True.intro⟩, step131068⟩, True.intro⟩, step131069⟩, True.intro⟩, True.intro⟩, step131070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44349 : Forces 14 118 12 [1,5,0,9,0,2,0,10,11,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83222
  decide +kernel

theorem step44350 : Forces 14 118 12 [1,5,0,9,0,2,0,10,0,11,8,4,3] [] Required := by
  refine priced 10002 [(208,p 0xd96941324e622394824418820c2),(1459,p 0xb94941120e61e314824418820c2),(416,p 0x4a523c7398314a),(209,p 0x94a4314a)] ?_
  decide +kernel

theorem step23674 : Forces 14 118 11 [1,5,0,9,0,2,0,10,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44346⟩, True.intro⟩, step44347⟩, True.intro⟩, step44348⟩, True.intro⟩, step44349⟩, step44350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44351 : Forces 14 118 12 [1,5,0,9,0,2,0,0,10,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44352 : Forces 14 118 12 [1,5,11,9,0,2,0,0,10,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x36529255320e61e3148),(1,p 0x3252924d11ce61e3148)] ?_
  decide +kernel

theorem step44353 : Forces 14 118 12 [1,5,0,9,11,2,0,0,10,0,8,4,3] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44354 : Forces 14 118 12 [1,5,0,9,0,2,11,0,10,0,8,4,3] [] Required := by
  refine priced 10000 [(385,p 0x1b35492a4a0e250622394834418820c2),(769,p 0x1b2d492a4a0e25061e394824418820c2),(384,p 0x17294926420e21061e314824418820c2)] ?_
  decide +kernel

theorem step131071 : Forces 14 118 14 [1,5,0,9,0,2,0,11,10,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131072 : Forces 14 118 14 [1,5,13,9,0,2,0,11,10,0,8,4,3] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step131073 : Forces 14 118 14 [1,5,0,9,13,2,0,11,10,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131074 : Forces 14 118 14 [1,5,0,9,0,2,13,11,10,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131075 : Forces 14 118 14 [1,5,0,9,0,2,0,11,10,13,8,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step83223 : Forces 14 118 13 [1,5,0,9,0,2,0,11,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step131071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131072⟩, True.intro⟩, step131073⟩, True.intro⟩, step131074⟩, True.intro⟩, True.intro⟩, step131075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44355 : Forces 14 118 12 [1,5,0,9,0,2,0,11,10,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83223
  decide +kernel

theorem step44356 : Forces 14 118 12 [1,5,0,9,0,2,0,0,10,11,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23675 : Forces 14 118 11 [1,5,0,9,0,2,0,0,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step44351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44352⟩, True.intro⟩, step44353⟩, True.intro⟩, step44354⟩, step44355⟩, True.intro⟩, step44356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23676 : Forces 14 118 11 [1,5,0,9,0,2,0,0,0,10,8,4,3] [] Required := by
  refine priced 10004 [(108,p 0x1b6d528e626414834618830c2),(161,p 0x1b5d528e622414834618830c2),(161,p 0x1b5d524e622394834618830c2),(645,p 0x1755320e61e314824418820c2),(162,p 0x1555320e61e314824418820c2)] ?_
  decide +kernel

theorem step12623 : Forces 14 118 10 [1,5,0,9,0,2,0,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step23670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23671⟩, True.intro⟩, step23672⟩, True.intro⟩, step23673⟩, step23674⟩, step23675⟩, step23676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12624 : Forces 14 118 10 [1,5,0,0,9,2,0,0,0,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0x6db6d324e610728d34618830c2),(4,p 0x55344f1ce61218c6)] ?_
  decide +kernel

theorem step12625 : Forces 14 118 10 [1,5,0,0,0,2,9,0,0,0,8,4,3] [] Required := by
  refine priced 9999 [(741,p 0x6d754941c4a0c44f24418820c2),(740,p 0x6d74c941c420c3cd24418820c2),(371,p 0xaa642103491c318818c2),(741,p 0x4a52)] ?_
  decide +kernel

theorem step23677 : Forces 14 118 11 [1,5,0,0,0,2,0,9,0,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23678 : Forces 14 118 11 [1,5,10,0,0,2,0,9,0,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step44357 : Forces 14 118 12 [1,5,0,10,0,2,0,9,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44358 : Forces 14 118 12 [1,5,11,10,0,2,0,9,0,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x36a94941320e61e3148),(1,p 0x32a9294111ce61a3148),(1,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step44359 : Forces 14 118 12 [1,5,0,10,11,2,0,9,0,0,8,4,3] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44360 : Forces 14 118 12 [1,5,0,10,0,2,11,9,0,0,8,4,3] [] Required := by
  refine priced 10002 [(1667,p 0xdaa525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step131076 : Forces 14 118 14 [1,5,0,10,0,2,0,9,11,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131077 : Forces 14 118 14 [1,5,13,10,0,2,0,9,11,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step131078 : Forces 14 118 14 [1,5,0,10,13,2,0,9,11,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131079 : Forces 14 118 14 [1,5,0,10,0,2,13,9,11,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131080 : Forces 14 118 14 [1,5,0,10,0,2,0,9,11,13,8,4,3] [] Required := by
  refine priced 10003 [(227,p 0x1528e626394834618830c2),(228,p 0x1524e622394834618830c2),(454,p 0x1324e61e314824418820c2),(227,p 0x1120e61e314824418818c2),(228,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83224 : Forces 14 118 13 [1,5,0,10,0,2,0,9,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step131076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131077⟩, True.intro⟩, step131078⟩, True.intro⟩, step131079⟩, True.intro⟩, True.intro⟩, step131080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44361 : Forces 14 118 12 [1,5,0,10,0,2,0,9,11,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83224
  decide +kernel

theorem step44362 : Forces 14 118 12 [1,5,0,10,0,2,0,9,0,11,8,4,3] [] Required := by
  refine priced 10002 [(208,p 0xd96941324e622394824418820c2),(1459,p 0xb94941120e61e314824418820c2),(416,p 0x4a523c7398314a),(209,p 0x94a4314a)] ?_
  decide +kernel

theorem step23679 : Forces 14 118 11 [1,5,0,10,0,2,0,9,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44358⟩, True.intro⟩, step44359⟩, True.intro⟩, step44360⟩, True.intro⟩, step44361⟩, step44362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23680 : Forces 14 118 11 [1,5,0,0,10,2,0,9,0,0,8,4,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step23681 : Forces 14 118 11 [1,5,0,0,0,2,10,9,0,0,8,4,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step44363 : Forces 14 118 12 [1,5,0,0,0,2,0,9,10,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44364 : Forces 14 118 12 [1,5,11,0,0,2,0,9,10,0,8,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b294914a41320e61e68841842082102),(1428,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step131081 : Forces 14 118 14 [1,5,0,11,0,2,0,9,10,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131082 : Forces 14 118 14 [1,5,13,11,0,2,0,9,10,0,8,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step131083 : Forces 14 118 14 [1,5,0,11,13,2,0,9,10,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131084 : Forces 14 118 14 [1,5,0,11,0,2,13,9,10,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131085 : Forces 14 118 14 [1,5,0,11,0,2,0,9,10,13,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83225 : Forces 14 118 13 [1,5,0,11,0,2,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step131081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131082⟩, True.intro⟩, step131083⟩, True.intro⟩, step131084⟩, True.intro⟩, True.intro⟩, step131085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44365 : Forces 14 118 12 [1,5,0,11,0,2,0,9,10,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83225
  decide +kernel

theorem step44366 : Forces 14 118 12 [1,5,0,0,11,2,0,9,10,0,8,4,3] [] Required := by
  refine priced 10003 [(175,p 0x1b35491aa41728e612729134618830c2),(176,p 0x1b35491aa41524e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step44367 : Forces 14 118 12 [1,5,0,0,0,2,11,9,10,0,8,4,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd524529044f24418820c2),(889,p 0x365a923cf24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step44368 : Forces 14 118 12 [1,5,0,0,0,2,0,9,10,11,8,4,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step23682 : Forces 14 118 11 [1,5,0,0,0,2,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step44363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44364⟩, step44365⟩, step44366⟩, True.intro⟩, step44367⟩, True.intro⟩, True.intro⟩, step44368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23683 : Forces 14 118 11 [1,5,0,0,0,2,0,9,0,10,8,4,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12626 : Forces 14 118 10 [1,5,0,0,0,2,0,9,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step23677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23678⟩, step23679⟩, step23680⟩, True.intro⟩, step23681⟩, True.intro⟩, step23682⟩, step23683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23684 : Forces 14 118 11 [1,5,0,0,0,2,0,0,9,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23685 : Forces 14 118 11 [1,5,10,0,0,2,0,0,9,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step44369 : Forces 14 118 12 [1,5,0,10,0,2,0,0,9,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44370 : Forces 14 118 12 [1,5,11,10,0,2,0,0,9,0,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x6cb524aa641cc3c62902946),(769,p 0x3652924d120e61e3148),(770,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step44371 : Forces 14 118 12 [1,5,0,10,11,2,0,0,9,0,8,4,3] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44372 : Forces 14 118 12 [1,5,0,10,0,2,11,0,9,0,8,4,3] [] Required := by
  refine priced 9999 [(444,p 0x1b35492a4a0e250622394824418820c2),(889,p 0x1b2d49264a0e25061e394824418820c2),(223,p 0x52944c841c314a1c318818c2),(444,p 0x14a508420314a1c318818c2)] ?_
  decide +kernel

theorem step131086 : Forces 14 118 14 [1,5,0,10,0,2,0,11,9,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131087 : Forces 14 118 14 [1,5,13,10,0,2,0,11,9,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step131088 : Forces 14 118 14 [1,5,0,10,13,2,0,11,9,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131089 : Forces 14 118 14 [1,5,0,10,0,2,13,11,9,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131090 : Forces 14 118 14 [1,5,0,10,0,2,0,11,9,13,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83226 : Forces 14 118 13 [1,5,0,10,0,2,0,11,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step131086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131087⟩, True.intro⟩, step131088⟩, True.intro⟩, step131089⟩, True.intro⟩, True.intro⟩, step131090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44373 : Forces 14 118 12 [1,5,0,10,0,2,0,11,9,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83226
  decide +kernel

theorem step44374 : Forces 14 118 12 [1,5,0,10,0,2,0,0,9,11,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23686 : Forces 14 118 11 [1,5,0,10,0,2,0,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step44369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44370⟩, True.intro⟩, step44371⟩, True.intro⟩, step44372⟩, step44373⟩, True.intro⟩, step44374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23687 : Forces 14 118 11 [1,5,0,0,10,2,0,0,9,0,8,4,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step23688 : Forces 14 118 11 [1,5,0,0,0,2,10,0,9,0,8,4,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step44375 : Forces 14 118 12 [1,5,0,0,0,2,0,10,9,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44376 : Forces 14 118 12 [1,5,11,0,0,2,0,10,9,0,8,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b294914a41320e61e68841842082102),(1428,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step131091 : Forces 14 118 14 [1,5,0,11,0,2,0,10,9,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131092 : Forces 14 118 14 [1,5,13,11,0,2,0,10,9,0,8,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step131093 : Forces 14 118 14 [1,5,0,11,13,2,0,10,9,0,8,4,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131094 : Forces 14 118 14 [1,5,0,11,0,2,13,10,9,0,8,4,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step131095 : Forces 14 118 14 [1,5,0,11,0,2,0,10,9,13,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83227 : Forces 14 118 13 [1,5,0,11,0,2,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step131091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131092⟩, True.intro⟩, step131093⟩, True.intro⟩, step131094⟩, True.intro⟩, True.intro⟩, step131095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44377 : Forces 14 118 12 [1,5,0,11,0,2,0,10,9,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83227
  decide +kernel

theorem step44378 : Forces 14 118 12 [1,5,0,0,11,2,0,10,9,0,8,4,3] [] Required := by
  refine priced 10003 [(175,p 0x1b35491aa41728e612729134618830c2),(176,p 0x1b35491aa41524e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step44379 : Forces 14 118 12 [1,5,0,0,0,2,11,10,9,0,8,4,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd524529044f24418820c2),(889,p 0x365a923cf24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step44380 : Forces 14 118 12 [1,5,0,0,0,2,0,10,9,11,8,4,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step23689 : Forces 14 118 11 [1,5,0,0,0,2,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step44375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44376⟩, step44377⟩, step44378⟩, True.intro⟩, step44379⟩, True.intro⟩, True.intro⟩, step44380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23690 : Forces 14 118 11 [1,5,0,0,0,2,0,0,9,10,8,4,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12627 : Forces 14 118 10 [1,5,0,0,0,2,0,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step23684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23685⟩, step23686⟩, step23687⟩, True.intro⟩, step23688⟩, step23689⟩, True.intro⟩, step23690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12628 : Forces 14 118 10 [1,5,0,0,0,2,0,0,0,9,8,4,3] [] Required := by
  refine priced 10000 [(278,p 0x36ba641cc3cd24418820c2),(139,p 0x36ba241cc3cd24418820c2),(277,p 0x2eaa241cc3cd24418820c2),(139,p 0x2e9a241cc3cd24418820c2),(834,p 0x2e9a241cc3cd24318818c2),(277,p 0x2a9a241cc34d24318818c2),(139,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step5944 : Forces 14 118 9 [1,5,0,0,0,2,0,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step12621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12622⟩, step12623⟩, step12624⟩, True.intro⟩, step12625⟩, step12626⟩, step12627⟩, step12628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step515 : Forces 14 118 6 [1,0,5,0,0,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x36db6caa51cc4cf1c831a3082),(416,p 0x36daaaa241cc3cd1083122082),(417,p 0x36baa9a241cc34910830e1882),(417,p 0x36aaa99e39cc34910830e1882)] ?_
  decide +kernel

theorem step516 : Forces 14 118 6 [1,0,0,5,0,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 10003 [(213,p 0x36db6caa49cc44829069a3082),(425,p 0x36db2aa649cc3c72906922082),(213,p 0x36daeaa649cc3c72905922082),(426,p 0x36daaaa641cc3c62904922082),(212,p 0x16b59321080a1082),(213,p 0x1321080a1082),(213,p 0xa1082)] ?_
  decide +kernel

theorem step517 : Forces 14 118 6 [1,0,0,0,5,2,0,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 11 13 7 ?_
  decide +kernel

theorem step518 : Forces 14 118 6 [1,0,0,0,0,2,5,0,0,0,0,4,3] [] Required := by
  refine collision 5 7 11 13 7 ?_
  decide +kernel

theorem step519 : Forces 14 118 6 [1,0,0,0,0,2,0,5,0,0,0,4,3] [] Required := by
  refine priced 9998 [(370,p 0x36db66a5054a3989a269a3082),(741,p 0x36daa52504c839879a4922082),(370,p 0x36aa64a503c739869238e1882),(186,p 0xa1082)] ?_
  decide +kernel

theorem step520 : Forces 14 118 6 [1,0,0,0,0,2,0,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(172,p 0x36d9aa49b54a3989a279a3082),(171,p 0x36d9aa49954a39899e79a3082),(74,p 0x36d9aa4954c939889e6922082),(490,p 0x36d98a4954c939879a5922082),(98,p 0x36c96a4934c939879a4922082),(49,p 0xd94a5133c739869248e1882),(245,p 0xd94a5133c739869238e1882),(711,p 0xa1082)] ?_
  decide +kernel

theorem step521 : Forces 14 118 6 [1,0,0,0,0,2,0,0,0,5,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x366ad46d954a39899e79a3082),(208,p 0x366ad46554c839879a4922082),(208,p 0x366ad45554c839879a4922082),(209,p 0x366ad455544839879a4922082),(208,p 0x366ad455544839879248e1882),(625,p 0xa1082)] ?_
  decide +kernel

theorem step522 : Forces 14 118 6 [1,0,0,0,0,2,0,0,0,0,5,4,3] [] Required := by
  refine priced 10001 [(268,p 0x1b6db5493989a269a3082),(178,p 0x1b6d74c939889e6922082),(90,p 0x1b5d54c939889a4922082),(312,p 0x1b5d34c939879a4922082),(313,p 0x1b5d344839879a4922082),(357,p 0x154d33c739869238e1882),(89,p 0x21080a1082),(89,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
