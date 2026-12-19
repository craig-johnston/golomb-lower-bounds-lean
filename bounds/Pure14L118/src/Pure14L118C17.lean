import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5629 : Forces 14 118 9 [1,2,0,0,0,6,0,0,0,7,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5630 : Forces 14 118 9 [1,2,8,0,0,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 9997 [(370,p 0xd9ab51b5d528e62278c41862083102),(926,p 0xd9ab51555120e61e58841842082102),(185,p 0x16b59544f1ce61a2108),(371,p 0x16b59544f1ce6162108),(185,p 0x16b59344739c294a),(556,p 0x4c8420294a)] ?_
  decide +kernel

theorem step5631 : Forces 14 118 9 [1,2,0,8,0,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step22926 : Forces 14 118 11 [1,2,0,0,8,6,0,0,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step22927 : Forces 14 118 11 [1,2,10,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8db2a94730839478c41862083102),(833,p 0x6cd5a8aaa890730739458841842082102),(417,p 0x5ad65513c73982108),(416,p 0x9a239ce)] ?_
  decide +kernel

theorem step22928 : Forces 14 118 11 [1,2,0,10,8,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94730939441c834618830c2),(161,p 0x6cd5a8daea94730839441c834618830c2),(161,p 0x6cd5a8daea92730839439c834618830c2),(645,p 0x366ad45d54c839839ca24418820c2),(162,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step22929 : Forces 14 118 11 [1,2,0,0,8,6,10,0,0,7,0,5,4] [] Required := by
  refine priced 10003 [(333,p 0x6cd5a8dae520e290612828f34618830c2),(334,p 0x6cd5a8dae520e250610828f34618830c2),(666,p 0x3662d4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step43404 : Forces 14 118 12 [1,2,0,0,8,6,0,10,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43405 : Forces 14 118 12 [1,2,11,0,8,6,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step43406 : Forces 14 118 12 [1,2,0,11,8,6,0,10,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43407 : Forces 14 118 12 [1,2,0,0,8,6,11,10,0,7,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0524e292612928f34618830c2),(476,p 0xd9ab515292812938d24418820c2),(477,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step43408 : Forces 14 118 12 [1,2,0,0,8,6,0,10,11,7,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51320e60e728b24418820c2)] ?_
  decide +kernel

theorem step43409 : Forces 14 118 12 [1,2,0,0,8,6,0,10,0,7,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22930 : Forces 14 118 11 [1,2,0,0,8,6,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43405⟩, step43406⟩, True.intro⟩, True.intro⟩, step43407⟩, True.intro⟩, step43408⟩, True.intro⟩, step43409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22931 : Forces 14 118 11 [1,2,0,0,8,6,0,0,10,7,0,5,4] [] Required := by
  refine priced 10003 [(741,p 0x6cd5a86ad265528e612728f34618830c2),(370,p 0x1b316a2278e73091c318818c2)] ?_
  decide +kernel

theorem step22932 : Forces 14 118 11 [1,2,0,0,8,6,0,0,0,7,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5d524e610728f34518828c2),(167,p 0x1b55320e610728f2c518828c2),(166,p 0x1955320e60e728d2c518828c2),(667,p 0x154d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step12425 : Forces 14 118 10 [1,2,0,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22927⟩, step22928⟩, True.intro⟩, True.intro⟩, step22929⟩, step22930⟩, step22931⟩, True.intro⟩, step22932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5632 : Forces 14 118 9 [1,2,0,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12425
  decide +kernel

theorem step22933 : Forces 14 118 11 [1,2,0,0,0,6,8,0,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step22934 : Forces 14 118 11 [1,2,10,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8db2520e29062278c41862083102),(833,p 0x6cd5a8aaa420e21061e58841842082102),(417,p 0x16b59521081a2108),(416,p 0x4c8420294a)] ?_
  decide +kernel

theorem step22935 : Forces 14 118 11 [1,2,0,10,0,6,8,0,0,7,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6520e290626414834618830c2),(161,p 0x6cd5a8dae520e290622414834618830c2),(161,p 0x6cd5a8dae520e250622394834618830c2),(645,p 0x6cd5a8baa4a0e21061e314824418820c2),(162,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43410 : Forces 14 118 12 [1,2,0,0,10,6,8,0,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43411 : Forces 14 118 12 [1,2,11,0,10,6,8,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step43412 : Forces 14 118 12 [1,2,0,11,10,6,8,0,0,7,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step43413 : Forces 14 118 12 [1,2,0,0,10,6,8,11,0,7,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0524e292612928f34618830c2),(476,p 0xd9ab515292812938d24418820c2),(477,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step43414 : Forces 14 118 12 [1,2,0,0,10,6,8,0,11,7,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e290610828f34518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a899083891c318818c2)] ?_
  decide +kernel

theorem step43415 : Forces 14 118 12 [1,2,0,0,10,6,8,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22936 : Forces 14 118 11 [1,2,0,0,10,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43411⟩, step43412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43413⟩, step43414⟩, True.intro⟩, step43415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22937 : Forces 14 118 11 [1,2,0,0,0,6,8,10,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step22938 : Forces 14 118 11 [1,2,0,0,0,6,8,0,10,7,0,5,4] [] Required := by
  refine priced 10002 [(533,p 0x6cd5a86ad254a41c520c44f2c518828c2),(267,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(267,p 0x6cd5a862d254941c4a0c3cd24418820c2),(266,p 0xc5ac42103491c318818c2),(134,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step22939 : Forces 14 118 11 [1,2,0,0,0,6,8,0,0,7,10,5,4] [] Required := by
  refine priced 10001 [(556,p 0x1954941c420c3cd24418820c2),(555,p 0x174c841c420c3cd24418820c2),(556,p 0x174c841c420c3cb1c318818c2),(555,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step12426 : Forces 14 118 10 [1,2,0,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22934⟩, step22935⟩, step22936⟩, True.intro⟩, True.intro⟩, step22937⟩, step22938⟩, True.intro⟩, step22939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5633 : Forces 14 118 9 [1,2,0,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12426
  decide +kernel

theorem step22940 : Forces 14 118 11 [1,2,0,0,0,6,0,8,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22941 : Forces 14 118 11 [1,2,10,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a8d98941528e62278c41862083102),(869,p 0x6cd5a8a94941120e61e58841842082102),(870,p 0x12948739c294a)] ?_
  decide +kernel

theorem step22942 : Forces 14 118 11 [1,2,0,10,0,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43416 : Forces 14 118 12 [1,2,0,0,10,6,0,8,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82584 : Forces 14 118 13 [1,2,11,0,10,6,0,8,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82585 : Forces 14 118 13 [1,2,11,12,10,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step82586 : Forces 14 118 13 [1,2,11,0,10,6,12,8,0,7,0,5,4] [] Required := by
  refine priced 10002 [(323,p 0x1b356a366250292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step82587 : Forces 14 118 13 [1,2,11,0,10,6,0,8,12,7,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x1b356a1ab48d5a0a94730939478c41862083102),(3,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0x1b356a1ab48c5a0a92730939478c41862082902),(3,p 0x365ad44473982108)] ?_
  decide +kernel

theorem step82588 : Forces 14 118 13 [1,2,11,0,10,6,0,8,0,7,12,5,4] [] Required := by
  refine priced 6 [(1,p 0x5ca4a0990730739468841842082102)] ?_
  decide +kernel

theorem step43417 : Forces 14 118 12 [1,2,11,0,10,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82585⟩, True.intro⟩, True.intro⟩, step82586⟩, True.intro⟩, step82587⟩, True.intro⟩, step82588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43418 : Forces 14 118 12 [1,2,0,11,10,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 9996 [(180,p 0x366ad46cd4a0b94730939441c834618830c2),(90,p 0x366ad46cd4a0a92730839441c834618830c2),(45,p 0x366ad46cd4a0a92730839439c834618830c2),(90,p 0x366ad46cb4a0a92730839439c834618830c2),(856,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43419 : Forces 14 118 12 [1,2,0,0,10,6,11,8,0,7,0,5,4] [] Required := by
  refine priced 10003 [(351,p 0x366ad46cc4a0524e292612928f34618830c2),(877,p 0xd9ab515292812938d24418820c2),(176,p 0x6cc5a8a9494091c318818c2)] ?_
  decide +kernel

theorem step43420 : Forces 14 118 12 [1,2,0,0,10,6,0,8,11,7,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51320e60e728b24418820c2)] ?_
  decide +kernel

theorem step43421 : Forces 14 118 12 [1,2,0,0,10,6,0,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22943 : Forces 14 118 11 [1,2,0,0,10,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43417⟩, step43418⟩, True.intro⟩, True.intro⟩, step43419⟩, True.intro⟩, step43420⟩, True.intro⟩, step43421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22944 : Forces 14 118 11 [1,2,0,0,0,6,10,8,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step22945 : Forces 14 118 11 [1,2,0,0,0,6,0,8,10,7,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step22946 : Forces 14 118 11 [1,2,0,0,0,6,0,8,0,7,10,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12427 : Forces 14 118 10 [1,2,0,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22941⟩, step22942⟩, step22943⟩, True.intro⟩, step22944⟩, True.intro⟩, step22945⟩, True.intro⟩, step22946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5634 : Forces 14 118 9 [1,2,0,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12427
  decide +kernel

theorem step5635 : Forces 14 118 9 [1,2,0,0,0,6,0,0,8,7,0,5,4] [] Required := by
  refine priced 10001 [(379,p 0xd9ab50d5a4caa51cc4cf34618830c2),(227,p 0xd9ab50d5a4baa49cc44f34518828c2),(227,p 0xd9ab50d5a4aa649cc3cd24418820c2),(152,p 0x6cd5a8aa641cc3cd24418820c2),(303,p 0xc5ac89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5636 : Forces 14 118 9 [1,2,0,0,0,6,0,0,0,7,8,5,4] [] Required := by
  refine priced 10002 [(517,p 0x36baa49cc44f34518828c2),(62,p 0x2eaa641cc44f2c518828c2),(27,p 0x2eaa641cc3cd2c518828c2),(418,p 0x2eaa641cc3cd24418820c2),(27,p 0x2e9a639cc3cd24418820c2),(10,p 0x269a239cc34d1c318818c2),(99,p 0x269a239cc34b1c318818c2),(275,p 0x269a239cc3491c318818c2),(10,p 0x9a641ce3491c318818c2),(79,p 0x4d320e71a48e18c4),(10,p 0x4d120e71648e18c4),(179,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step2411 : Forces 14 118 8 [1,2,0,0,0,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step5629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5630⟩, step5631⟩, step5632⟩, True.intro⟩, step5633⟩, step5634⟩, step5635⟩, True.intro⟩, step5636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5637 : Forces 14 118 9 [1,2,0,0,0,6,0,0,0,0,7,5,4] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5638 : Forces 14 118 9 [1,2,8,0,0,6,0,0,0,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step5639 : Forces 14 118 9 [1,2,0,8,0,6,0,0,0,0,7,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6db65524e622414834618830c2),(833,p 0x6d74d320e61e314824418820c2),(417,p 0x9a239ce),(416,p 0x264210)] ?_
  decide +kernel

theorem step5640 : Forces 14 118 9 [1,2,0,0,8,6,0,0,0,0,7,5,4] [] Required := by
  refine priced 50 [(3,p 0x6db65524e612728f34618830c2),(1,p 0x6d54d120e60e728d24318818c2),(1,p 0x6554d11ce60e728b1c318818c2),(2,p 0x2e9a688e730b1c318818c2),(1,p 0x55344f1ce61218c6)] ?_
  decide +kernel

theorem step5641 : Forces 14 118 9 [1,2,0,0,0,6,8,0,0,0,7,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x6d74c941c420c3cd24418820c2),(238,p 0x2a9a6420e3491c318818c2),(238,p 0x2a9a2420e3491c318818c2),(714,p 0x154d121071a2108),(238,p 0x55321081a2108),(1191,p 0x4a52)] ?_
  decide +kernel

theorem step22947 : Forces 14 118 11 [1,2,0,0,0,6,0,8,0,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22948 : Forces 14 118 11 [1,2,10,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43422 : Forces 14 118 12 [1,2,0,10,0,6,0,8,0,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43423 : Forces 14 118 12 [1,2,11,10,0,6,0,8,0,0,7,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b6cd4a0992731118a40c51862883142),(4,p 0x36a9294111ce61a2948),(4,p 0xaa64a50447398314a),(4,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step43424 : Forces 14 118 12 [1,2,0,10,11,6,0,8,0,0,7,5,4] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43425 : Forces 14 118 12 [1,2,0,10,0,6,11,8,0,0,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xdaa525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step130768 : Forces 14 118 14 [1,2,0,10,0,6,0,8,11,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130769 : Forces 14 118 14 [1,2,13,10,0,6,0,8,11,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130770 : Forces 14 118 14 [1,2,0,10,13,6,0,8,11,0,7,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step130771 : Forces 14 118 14 [1,2,0,10,0,6,13,8,11,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130772 : Forces 14 118 14 [1,2,0,10,0,6,0,8,11,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82589 : Forces 14 118 13 [1,2,0,10,0,6,0,8,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step130768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130769⟩, True.intro⟩, step130770⟩, True.intro⟩, step130771⟩, True.intro⟩, True.intro⟩, step130772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43426 : Forces 14 118 12 [1,2,0,10,0,6,0,8,11,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82589
  decide +kernel

theorem step43427 : Forces 14 118 12 [1,2,0,10,0,6,0,8,0,11,7,5,4] [] Required := by
  refine priced 10002 [(213,p 0xd9a941524e62239482c518828c2),(213,p 0xb94941320e61e314824418820c2),(851,p 0xa94941320e61e314824418820c2),(212,p 0xa94941120e61a314824418818c2),(213,p 0xa9494111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22949 : Forces 14 118 11 [1,2,0,10,0,6,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step43422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43423⟩, True.intro⟩, step43424⟩, True.intro⟩, step43425⟩, True.intro⟩, step43426⟩, step43427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22950 : Forces 14 118 11 [1,2,0,0,10,6,0,8,0,0,7,5,4] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step22951 : Forces 14 118 11 [1,2,0,0,0,6,10,8,0,0,7,5,4] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step43428 : Forces 14 118 12 [1,2,0,0,0,6,0,8,10,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43429 : Forces 14 118 12 [1,2,11,0,0,6,0,8,10,0,7,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b35491aa41324e62268c41862083102),(4,p 0x6ca52488e730d2c420c2104),(4,p 0x14a5111ce61a2108),(4,p 0x14a50f1ce61a2108)] ?_
  decide +kernel

theorem step130773 : Forces 14 118 14 [1,2,0,11,0,6,0,8,10,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130774 : Forces 14 118 14 [1,2,13,11,0,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159594 : Forces 14 118 15 [1,2,0,11,13,6,0,8,10,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159595 : Forces 14 118 15 [1,2,14,11,13,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173245 : Forces 14 118 16 [1,2,0,11,13,6,14,8,10,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173246 : Forces 14 118 16 [1,2,15,11,13,6,14,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step173247 : Forces 14 118 16 [1,2,0,11,13,6,14,8,10,15,7,5,4] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159596 : Forces 14 118 15 [1,2,0,11,13,6,14,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step173245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159597 : Forces 14 118 15 [1,2,0,11,13,6,0,8,10,14,7,5,4] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step130775 : Forces 14 118 14 [1,2,0,11,13,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step159594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159596⟩, True.intro⟩, True.intro⟩, step159597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130776 : Forces 14 118 14 [1,2,0,11,0,6,13,8,10,0,7,5,4] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130777 : Forces 14 118 14 [1,2,0,11,0,6,0,8,10,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82590 : Forces 14 118 13 [1,2,0,11,0,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step130773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130774⟩, True.intro⟩, step130775⟩, True.intro⟩, step130776⟩, True.intro⟩, True.intro⟩, step130777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43430 : Forces 14 118 12 [1,2,0,11,0,6,0,8,10,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82590
  decide +kernel

theorem step130778 : Forces 14 118 14 [1,2,0,0,11,6,0,8,10,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130779 : Forces 14 118 14 [1,2,13,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130780 : Forces 14 118 14 [1,2,0,13,11,6,0,8,10,0,7,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48d520a92730939441c834618830c2),(666,p 0x2d4a2239cc1c318818c2)] ?_
  decide +kernel

theorem step130781 : Forces 14 118 14 [1,2,0,0,11,6,13,8,10,0,7,5,4] [] Required := by
  refine priced 10 [(1,p 0x1b314914a40d24418820c2),(2,p 0xa52848e18c4),(2,p 0x2108)] ?_
  decide +kernel

theorem step130782 : Forces 14 118 14 [1,2,0,0,11,6,0,8,10,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step82591 : Forces 14 118 13 [1,2,0,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step130778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130779⟩, step130780⟩, True.intro⟩, True.intro⟩, step130781⟩, True.intro⟩, True.intro⟩, step130782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43431 : Forces 14 118 12 [1,2,0,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82591
  decide +kernel

theorem step43432 : Forces 14 118 12 [1,2,0,0,0,6,11,8,10,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43433 : Forces 14 118 12 [1,2,0,0,0,6,0,8,10,11,7,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step22952 : Forces 14 118 11 [1,2,0,0,0,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step43428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43429⟩, step43430⟩, step43431⟩, True.intro⟩, step43432⟩, True.intro⟩, True.intro⟩, step43433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22953 : Forces 14 118 11 [1,2,0,0,0,6,0,8,0,10,7,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12428 : Forces 14 118 10 [1,2,0,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step22947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22948⟩, step22949⟩, step22950⟩, True.intro⟩, step22951⟩, True.intro⟩, step22952⟩, step22953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5642 : Forces 14 118 9 [1,2,0,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12428
  decide +kernel

theorem step22954 : Forces 14 118 11 [1,2,0,0,0,6,0,0,8,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22955 : Forces 14 118 11 [1,2,10,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43434 : Forces 14 118 12 [1,2,0,10,0,6,0,0,8,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43435 : Forces 14 118 12 [1,2,11,10,0,6,0,0,8,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x2e52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43436 : Forces 14 118 12 [1,2,0,10,11,6,0,0,8,0,7,5,4] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43437 : Forces 14 118 12 [1,2,0,10,0,6,11,0,8,0,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step130783 : Forces 14 118 14 [1,2,0,10,0,6,0,11,8,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130784 : Forces 14 118 14 [1,2,13,10,0,6,0,11,8,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130785 : Forces 14 118 14 [1,2,0,10,13,6,0,11,8,0,7,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step130786 : Forces 14 118 14 [1,2,0,10,0,6,13,11,8,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130787 : Forces 14 118 14 [1,2,0,10,0,6,0,11,8,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82592 : Forces 14 118 13 [1,2,0,10,0,6,0,11,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step130783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130784⟩, True.intro⟩, step130785⟩, True.intro⟩, step130786⟩, True.intro⟩, True.intro⟩, step130787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43438 : Forces 14 118 12 [1,2,0,10,0,6,0,11,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82592
  decide +kernel

theorem step43439 : Forces 14 118 12 [1,2,0,10,0,6,0,0,8,11,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22956 : Forces 14 118 11 [1,2,0,10,0,6,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step43434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43435⟩, True.intro⟩, step43436⟩, True.intro⟩, step43437⟩, step43438⟩, True.intro⟩, step43439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22957 : Forces 14 118 11 [1,2,0,0,10,6,0,0,8,0,7,5,4] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step22958 : Forces 14 118 11 [1,2,0,0,0,6,10,0,8,0,7,5,4] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step43440 : Forces 14 118 12 [1,2,0,0,0,6,0,10,8,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43441 : Forces 14 118 12 [1,2,11,0,0,6,0,10,8,0,7,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b35491aa41324e62268c41862083102),(4,p 0x6ca52488e730d2c420c2104),(4,p 0x14a5111ce61a2108),(4,p 0x14a50f1ce61a2108)] ?_
  decide +kernel

theorem step130788 : Forces 14 118 14 [1,2,0,11,0,6,0,10,8,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130789 : Forces 14 118 14 [1,2,13,11,0,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159598 : Forces 14 118 15 [1,2,0,11,13,6,0,10,8,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159599 : Forces 14 118 15 [1,2,14,11,13,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159600 : Forces 14 118 15 [1,2,0,11,13,6,14,10,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159601 : Forces 14 118 15 [1,2,0,11,13,6,0,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step130790 : Forces 14 118 14 [1,2,0,11,13,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step159598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159600⟩, True.intro⟩, True.intro⟩, step159601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159602 : Forces 14 118 15 [1,2,0,11,0,6,13,10,8,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159603 : Forces 14 118 15 [1,2,14,11,0,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159604 : Forces 14 118 15 [1,2,0,11,14,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159605 : Forces 14 118 15 [1,2,0,11,0,6,13,10,8,14,7,5,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step130791 : Forces 14 118 14 [1,2,0,11,0,6,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step159602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159603⟩, True.intro⟩, step159604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130792 : Forces 14 118 14 [1,2,0,11,0,6,0,10,8,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82593 : Forces 14 118 13 [1,2,0,11,0,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step130788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130789⟩, True.intro⟩, step130790⟩, True.intro⟩, step130791⟩, True.intro⟩, True.intro⟩, step130792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43442 : Forces 14 118 12 [1,2,0,11,0,6,0,10,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82593
  decide +kernel

theorem step130793 : Forces 14 118 14 [1,2,0,0,11,6,0,10,8,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130794 : Forces 14 118 14 [1,2,13,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159606 : Forces 14 118 15 [1,2,0,13,11,6,0,10,8,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159607 : Forces 14 118 15 [1,2,14,13,11,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159608 : Forces 14 118 15 [1,2,0,13,11,6,14,10,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159609 : Forces 14 118 15 [1,2,0,13,11,6,0,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step130795 : Forces 14 118 14 [1,2,0,13,11,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step159606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159608⟩, True.intro⟩, True.intro⟩, step159609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159610 : Forces 14 118 15 [1,2,0,0,11,6,13,10,8,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159611 : Forces 14 118 15 [1,2,14,0,11,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159612 : Forces 14 118 15 [1,2,0,14,11,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159613 : Forces 14 118 15 [1,2,0,0,11,6,13,10,8,14,7,5,4] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step130796 : Forces 14 118 14 [1,2,0,0,11,6,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step159610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159611⟩, step159612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130797 : Forces 14 118 14 [1,2,0,0,11,6,0,10,8,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step82594 : Forces 14 118 13 [1,2,0,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step130793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130794⟩, step130795⟩, True.intro⟩, True.intro⟩, step130796⟩, True.intro⟩, True.intro⟩, step130797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43443 : Forces 14 118 12 [1,2,0,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82594
  decide +kernel

theorem step43444 : Forces 14 118 12 [1,2,0,0,0,6,11,10,8,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43445 : Forces 14 118 12 [1,2,0,0,0,6,0,10,8,11,7,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step22959 : Forces 14 118 11 [1,2,0,0,0,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step43440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43441⟩, step43442⟩, step43443⟩, True.intro⟩, step43444⟩, True.intro⟩, True.intro⟩, step43445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22960 : Forces 14 118 11 [1,2,0,0,0,6,0,0,8,10,7,5,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12429 : Forces 14 118 10 [1,2,0,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step22954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22955⟩, step22956⟩, step22957⟩, True.intro⟩, step22958⟩, step22959⟩, True.intro⟩, step22960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5643 : Forces 14 118 9 [1,2,0,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12429
  decide +kernel

theorem step5644 : Forces 14 118 9 [1,2,0,0,0,6,0,0,0,8,7,5,4] [] Required := by
  refine priced 10002 [(517,p 0x36baa49cc44f34518828c2),(62,p 0x2eaa641cc44f2c518828c2),(27,p 0x2eaa641cc3cd2c518828c2),(418,p 0x2eaa641cc3cd24418820c2),(27,p 0x2e9a639cc3cd24418820c2),(10,p 0x269a239cc34d1c318818c2),(99,p 0x269a239cc34b1c318818c2),(275,p 0x269a239cc3491c318818c2),(10,p 0x9a641ce3491c318818c2),(79,p 0x4d320e71a48e18c4),(10,p 0x4d120e71648e18c4),(179,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step2412 : Forces 14 118 8 [1,2,0,0,0,6,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step5637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5638⟩, step5639⟩, step5640⟩, True.intro⟩, step5641⟩, step5642⟩, step5643⟩, step5644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2413 : Forces 14 118 8 [1,2,0,0,0,0,6,0,0,0,0,5,4] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step2414 : Forces 14 118 8 [1,2,7,0,0,0,6,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step2415 : Forces 14 118 8 [1,2,0,7,0,0,6,0,0,0,0,5,4] [] Required := by
  refine priced 10001 [(667,p 0x1b6db5ca41c9a239482c518828c2),(666,p 0x1b6554c941c89e314824418820c2)] ?_
  decide +kernel

end Pure14L118
