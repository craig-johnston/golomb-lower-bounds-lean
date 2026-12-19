import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5805 : Forces 14 118 9 [1,2,0,0,0,7,0,0,0,6,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5806 : Forces 14 118 9 [1,2,8,0,0,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 9997 [(370,p 0xd9ab51b5d528e62278c41862083102),(926,p 0xd9ab51555120e61e58841842082102),(185,p 0x16b59544f1ce61a2108),(371,p 0x16b59544f1ce6162108),(185,p 0x16b59344739c294a),(556,p 0x4c8420294a)] ?_
  decide +kernel

theorem step5807 : Forces 14 118 9 [1,2,0,8,0,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step23290 : Forces 14 118 11 [1,2,0,0,8,7,0,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step23291 : Forces 14 118 11 [1,2,10,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8db2a94730839478c41862083102),(833,p 0x6cd5a8aaa890730739458841842082102),(417,p 0x5ad65513c73982108),(416,p 0x9a239ce)] ?_
  decide +kernel

theorem step23292 : Forces 14 118 11 [1,2,0,10,8,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94730939441c834618830c2),(161,p 0x6cd5a8daea94730839441c834618830c2),(161,p 0x6cd5a8daea92730839439c834618830c2),(645,p 0x366ad45d54c839839ca24418820c2),(162,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step43902 : Forces 14 118 12 [1,2,0,0,8,7,10,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43903 : Forces 14 118 12 [1,2,11,0,8,7,10,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step43904 : Forces 14 118 12 [1,2,0,11,8,7,10,0,0,6,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step82869 : Forces 14 118 13 [1,2,0,0,8,7,10,11,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82870 : Forces 14 118 13 [1,2,12,0,8,7,10,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82871 : Forces 14 118 13 [1,2,0,12,8,7,10,11,0,6,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step82872 : Forces 14 118 13 [1,2,0,0,8,7,10,11,12,6,0,5,4] [] Required := by
  refine priced 9996 [(690,p 0x366ad4356916b40f2c518828c2),(344,p 0x1b356a1ab48d2c518828c2),(345,p 0xe18c4)] ?_
  decide +kernel

theorem step82873 : Forces 14 118 13 [1,2,0,0,8,7,10,11,0,6,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43905 : Forces 14 118 12 [1,2,0,0,8,7,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82870⟩, step82871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82872⟩, True.intro⟩, step82873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43906 : Forces 14 118 12 [1,2,0,0,8,7,10,0,11,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step43907 : Forces 14 118 12 [1,2,0,0,8,7,10,0,0,6,11,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step23293 : Forces 14 118 11 [1,2,0,0,8,7,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43903⟩, step43904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43905⟩, step43906⟩, True.intro⟩, step43907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43908 : Forces 14 118 12 [1,2,0,0,8,7,0,10,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43909 : Forces 14 118 12 [1,2,11,0,8,7,0,10,0,6,0,5,4] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step43910 : Forces 14 118 12 [1,2,0,11,8,7,0,10,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82874 : Forces 14 118 13 [1,2,0,0,8,7,11,10,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82875 : Forces 14 118 13 [1,2,12,0,8,7,11,10,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82876 : Forces 14 118 13 [1,2,0,12,8,7,11,10,0,6,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82877 : Forces 14 118 13 [1,2,0,0,8,7,11,10,12,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82878 : Forces 14 118 13 [1,2,0,0,8,7,11,10,0,6,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43911 : Forces 14 118 12 [1,2,0,0,8,7,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82875⟩, step82876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82877⟩, True.intro⟩, step82878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43912 : Forces 14 118 12 [1,2,0,0,8,7,0,10,11,6,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51320e60e728b24418820c2)] ?_
  decide +kernel

theorem step43913 : Forces 14 118 12 [1,2,0,0,8,7,0,10,0,6,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23294 : Forces 14 118 11 [1,2,0,0,8,7,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43909⟩, step43910⟩, True.intro⟩, True.intro⟩, step43911⟩, True.intro⟩, step43912⟩, True.intro⟩, step43913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23295 : Forces 14 118 11 [1,2,0,0,8,7,0,0,10,6,0,5,4] [] Required := by
  refine priced 10003 [(741,p 0x6cd5a86ad265528e612728f34618830c2),(370,p 0x1b316a2278e73091c318818c2)] ?_
  decide +kernel

theorem step23296 : Forces 14 118 11 [1,2,0,0,8,7,0,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step12477 : Forces 14 118 10 [1,2,0,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23291⟩, step23292⟩, True.intro⟩, True.intro⟩, step23293⟩, step23294⟩, step23295⟩, True.intro⟩, step23296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5808 : Forces 14 118 9 [1,2,0,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12477
  decide +kernel

theorem step23297 : Forces 14 118 11 [1,2,0,0,0,7,8,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step23298 : Forces 14 118 11 [1,2,10,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step23299 : Forces 14 118 11 [1,2,0,10,0,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6520e290626414834618830c2),(161,p 0x6cd5a8dae520e290622414834618830c2),(161,p 0x6cd5a8dae520e250622394834618830c2),(645,p 0x6cd5a8baa4a0e21061e314824418820c2),(162,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43914 : Forces 14 118 12 [1,2,0,0,10,7,8,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43915 : Forces 14 118 12 [1,2,11,0,10,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step43916 : Forces 14 118 12 [1,2,0,11,10,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step82879 : Forces 14 118 13 [1,2,0,0,10,7,8,11,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82880 : Forces 14 118 13 [1,2,12,0,10,7,8,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step82881 : Forces 14 118 13 [1,2,0,12,10,7,8,11,0,6,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step82882 : Forces 14 118 13 [1,2,0,0,10,7,8,11,12,6,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step82883 : Forces 14 118 13 [1,2,0,0,10,7,8,11,0,6,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43917 : Forces 14 118 12 [1,2,0,0,10,7,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82880⟩, step82881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82882⟩, True.intro⟩, step82883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43918 : Forces 14 118 12 [1,2,0,0,10,7,8,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step43919 : Forces 14 118 12 [1,2,0,0,10,7,8,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step23300 : Forces 14 118 11 [1,2,0,0,10,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43915⟩, step43916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43917⟩, step43918⟩, True.intro⟩, step43919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23301 : Forces 14 118 11 [1,2,0,0,0,7,8,10,0,6,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23302 : Forces 14 118 11 [1,2,0,0,0,7,8,0,10,6,0,5,4] [] Required := by
  refine priced 10002 [(533,p 0x6cd5a86ad254a41c520c44f2c518828c2),(267,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(267,p 0x6cd5a862d254941c4a0c3cd24418820c2),(266,p 0xc5ac42103491c318818c2),(134,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step23303 : Forces 14 118 11 [1,2,0,0,0,7,8,0,0,6,10,5,4] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step12478 : Forces 14 118 10 [1,2,0,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23298⟩, step23299⟩, step23300⟩, True.intro⟩, True.intro⟩, step23301⟩, step23302⟩, True.intro⟩, step23303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5809 : Forces 14 118 9 [1,2,0,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12478
  decide +kernel

theorem step23304 : Forces 14 118 11 [1,2,0,0,0,7,0,8,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23305 : Forces 14 118 11 [1,2,10,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a8d98941528e62278c41862083102),(869,p 0x6cd5a8a94941120e61e58841842082102),(870,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23306 : Forces 14 118 11 [1,2,0,10,0,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43920 : Forces 14 118 12 [1,2,0,0,10,7,0,8,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82884 : Forces 14 118 13 [1,2,11,0,10,7,0,8,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82885 : Forces 14 118 13 [1,2,11,12,10,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173303 : Forces 14 118 16 [1,2,11,0,10,7,12,8,0,6,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173304 : Forces 14 118 16 [1,2,11,15,10,7,12,8,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step173305 : Forces 14 118 16 [1,2,11,0,10,7,12,8,15,6,0,5,4] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step173306 : Forces 14 118 16 [1,2,11,0,10,7,12,8,0,6,15,5,4] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step159722 : Forces 14 118 15 [1,2,11,0,10,7,12,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173305⟩, True.intro⟩, step173306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130933 : Forces 14 118 14 [1,2,11,0,10,7,12,8,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step159722
  decide +kernel

theorem step82886 : Forces 14 118 13 [1,2,11,0,10,7,12,8,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step130933
  decide +kernel

theorem step82887 : Forces 14 118 13 [1,2,11,0,10,7,0,8,12,6,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x1b356a1ab48d5a0a94730939478c41862083102),(3,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0x1b356a1ab48c5a0a92730939478c41862082902),(3,p 0x365ad44473982108)] ?_
  decide +kernel

theorem step82888 : Forces 14 118 13 [1,2,11,0,10,7,0,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43921 : Forces 14 118 12 [1,2,11,0,10,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82885⟩, True.intro⟩, True.intro⟩, step82886⟩, True.intro⟩, step82887⟩, True.intro⟩, step82888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43922 : Forces 14 118 12 [1,2,0,11,10,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82889 : Forces 14 118 13 [1,2,0,0,10,7,11,8,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130934 : Forces 14 118 14 [1,2,12,0,10,7,11,8,0,6,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130935 : Forces 14 118 14 [1,2,12,13,10,7,11,8,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step130936 : Forces 14 118 14 [1,2,12,0,10,7,11,8,13,6,0,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130937 : Forces 14 118 14 [1,2,12,0,10,7,11,8,0,6,13,5,4] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step82890 : Forces 14 118 13 [1,2,12,0,10,7,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step130934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130936⟩, True.intro⟩, step130937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82891 : Forces 14 118 13 [1,2,0,12,10,7,11,8,0,6,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step82892 : Forces 14 118 13 [1,2,0,0,10,7,11,8,12,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82893 : Forces 14 118 13 [1,2,0,0,10,7,11,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43923 : Forces 14 118 12 [1,2,0,0,10,7,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82890⟩, step82891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82892⟩, True.intro⟩, step82893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43924 : Forces 14 118 12 [1,2,0,0,10,7,0,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step43925 : Forces 14 118 12 [1,2,0,0,10,7,0,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step23307 : Forces 14 118 11 [1,2,0,0,10,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43921⟩, step43922⟩, True.intro⟩, True.intro⟩, step43923⟩, True.intro⟩, step43924⟩, True.intro⟩, step43925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23308 : Forces 14 118 11 [1,2,0,0,0,7,10,8,0,6,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23309 : Forces 14 118 11 [1,2,0,0,0,7,0,8,10,6,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step23310 : Forces 14 118 11 [1,2,0,0,0,7,0,8,0,6,10,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12479 : Forces 14 118 10 [1,2,0,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23305⟩, step23306⟩, step23307⟩, True.intro⟩, step23308⟩, True.intro⟩, step23309⟩, True.intro⟩, step23310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5810 : Forces 14 118 9 [1,2,0,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12479
  decide +kernel

theorem step5811 : Forces 14 118 9 [1,2,0,0,0,7,0,0,8,6,0,5,4] [] Required := by
  refine priced 10001 [(379,p 0xd9ab50d5a4caa51cc4cf34618830c2),(227,p 0xd9ab50d5a4baa49cc44f34518828c2),(227,p 0xd9ab50d5a4aa649cc3cd24418820c2),(152,p 0x6cd5a8aa641cc3cd24418820c2),(303,p 0xc5ac89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5812 : Forces 14 118 9 [1,2,0,0,0,7,0,0,0,6,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2444 : Forces 14 118 8 [1,2,0,0,0,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step5805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5806⟩, step5807⟩, step5808⟩, True.intro⟩, step5809⟩, step5810⟩, step5811⟩, True.intro⟩, step5812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5813 : Forces 14 118 9 [1,2,0,0,0,0,7,0,0,6,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step5814 : Forces 14 118 9 [1,2,8,0,0,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 10001 [(385,p 0xd9ab51b54a41c8a268a41852082902),(384,p 0xd9ab51954a41c8a268a41852082902),(385,p 0xd9ab51554941c89e58841842082102),(1154,p 0x5ad64c84207962108),(384,p 0x1321081a294a)] ?_
  decide +kernel

theorem step5815 : Forces 14 118 9 [1,2,0,8,0,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step23311 : Forces 14 118 11 [1,2,0,0,8,0,7,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23312 : Forces 14 118 11 [1,2,10,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 40 [(1,p 0x6cd5a8daa520e4c831478a41852082902),(1,p 0x6cd5a8daa520e44831478a41852082902),(1,p 0x6cd5a8caa520e44831478a41852082902),(1,p 0x6cd5a8baa520e44831468a41852082902),(1,p 0xc5ac9a2420e3c63142108),(5,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step23313 : Forces 14 118 11 [1,2,0,10,8,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 10000 [(588,p 0x6cd5a8daa520e4c831439882c518828c2),(196,p 0x6cd5a8caa520e4c831439882c518828c2),(196,p 0x366ad4555250722418a24418820c2),(196,p 0x366ad4555250722398a24418820c2),(197,p 0x365ad455121071e398a1c318818c2)] ?_
  decide +kernel

theorem step43926 : Forces 14 118 12 [1,2,0,0,8,10,7,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43927 : Forces 14 118 12 [1,2,11,0,8,10,7,0,0,6,0,5,4] [] Required := by
  refine priced 11 [(1,p 0x366ad4655290712830841478a41852082902),(1,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step43928 : Forces 14 118 12 [1,2,0,11,8,10,7,0,0,6,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step43929 : Forces 14 118 12 [1,2,0,0,8,10,7,11,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43930 : Forces 14 118 12 [1,2,0,0,8,10,7,0,11,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step43931 : Forces 14 118 12 [1,2,0,0,8,10,7,0,0,6,11,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step23314 : Forces 14 118 11 [1,2,0,0,8,10,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43927⟩, step43928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43929⟩, step43930⟩, True.intro⟩, step43931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43932 : Forces 14 118 12 [1,2,0,0,8,0,7,10,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43933 : Forces 14 118 12 [1,2,11,0,8,0,7,10,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step43934 : Forces 14 118 12 [1,2,0,11,8,0,7,10,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82894 : Forces 14 118 13 [1,2,0,0,8,11,7,10,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130938 : Forces 14 118 14 [1,2,12,0,8,11,7,10,0,6,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130939 : Forces 14 118 14 [1,2,12,13,8,11,7,10,0,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step130940 : Forces 14 118 14 [1,2,12,0,8,11,7,10,13,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step130941 : Forces 14 118 14 [1,2,12,0,8,11,7,10,0,6,13,5,4] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step82895 : Forces 14 118 13 [1,2,12,0,8,11,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step130938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130940⟩, True.intro⟩, step130941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82896 : Forces 14 118 13 [1,2,0,12,8,11,7,10,0,6,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step82897 : Forces 14 118 13 [1,2,0,0,8,11,7,10,12,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82898 : Forces 14 118 13 [1,2,0,0,8,11,7,10,0,6,12,5,4] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step43935 : Forces 14 118 12 [1,2,0,0,8,11,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82895⟩, step82896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82897⟩, True.intro⟩, step82898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43936 : Forces 14 118 12 [1,2,0,0,8,0,7,10,11,6,0,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step43937 : Forces 14 118 12 [1,2,0,0,8,0,7,10,0,6,11,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step23315 : Forces 14 118 11 [1,2,0,0,8,0,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43933⟩, step43934⟩, True.intro⟩, step43935⟩, True.intro⟩, True.intro⟩, step43936⟩, True.intro⟩, step43937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23316 : Forces 14 118 11 [1,2,0,0,8,0,7,0,10,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step23317 : Forces 14 118 11 [1,2,0,0,8,0,7,0,0,6,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12480 : Forces 14 118 10 [1,2,0,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23312⟩, step23313⟩, True.intro⟩, step23314⟩, True.intro⟩, step23315⟩, step23316⟩, True.intro⟩, step23317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5816 : Forces 14 118 9 [1,2,0,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12480
  decide +kernel

theorem step23318 : Forces 14 118 11 [1,2,0,0,0,8,7,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step23319 : Forces 14 118 11 [1,2,10,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step23320 : Forces 14 118 11 [1,2,0,10,0,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6520e290626414834618830c2),(161,p 0x6cd5a8dae520e290622414834618830c2),(161,p 0x6cd5a8dae520e250622394834618830c2),(645,p 0x6cd5a8baa4a0e21061e314824418820c2),(162,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43938 : Forces 14 118 12 [1,2,0,0,10,8,7,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43939 : Forces 14 118 12 [1,2,11,0,10,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 11 [(1,p 0x366ad4655290712830841478a41852082902),(1,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step43940 : Forces 14 118 12 [1,2,0,11,10,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step43941 : Forces 14 118 12 [1,2,0,0,10,8,7,11,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43942 : Forces 14 118 12 [1,2,0,0,10,8,7,0,11,6,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e290610828f34518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a899083891c318818c2)] ?_
  decide +kernel

theorem step43943 : Forces 14 118 12 [1,2,0,0,10,8,7,0,0,6,11,5,4] [] Required := by
  refine priced 3 [(1,p 0x2a990838b1c318818c2)] ?_
  decide +kernel

theorem step23321 : Forces 14 118 11 [1,2,0,0,10,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43939⟩, step43940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43941⟩, step43942⟩, True.intro⟩, step43943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23322 : Forces 14 118 11 [1,2,0,0,0,8,7,10,0,6,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23323 : Forces 14 118 11 [1,2,0,0,0,8,7,0,10,6,0,5,4] [] Required := by
  refine priced 10002 [(533,p 0x6cd5a86ad254a41c520c44f2c518828c2),(267,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(267,p 0x6cd5a862d254941c4a0c3cd24418820c2),(266,p 0xc5ac42103491c318818c2),(134,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step23324 : Forces 14 118 11 [1,2,0,0,0,8,7,0,0,6,10,5,4] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step12481 : Forces 14 118 10 [1,2,0,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23319⟩, step23320⟩, step23321⟩, True.intro⟩, True.intro⟩, step23322⟩, step23323⟩, True.intro⟩, step23324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5817 : Forces 14 118 9 [1,2,0,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12481
  decide +kernel

theorem step5818 : Forces 14 118 9 [1,2,0,0,0,0,7,8,0,6,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0xd9ab519292814939344f2c518828c2),(476,p 0xd9ab517292814939144d24418820c2),(477,p 0xd9ab51529281293913cb24418820c2),(476,p 0x294a)] ?_
  decide +kernel

theorem step5819 : Forces 14 118 9 [1,2,0,0,0,0,7,0,8,6,0,5,4] [] Required := by
  refine priced 9999 [(119,p 0xd9ab50d5a4b9483954cf34518828c2),(595,p 0xd9ab50d5a4b94839344f34518828c2),(119,p 0xd9ab50d5a4b94839344f2c518828c2),(119,p 0xd9ab50d5a4a9483933cb24418820c2),(60,p 0xc5ac990838f2c91c318818c2),(238,p 0x316b10840f2c91c318818c2),(60,p 0x10840f2c91c318818c2)] ?_
  decide +kernel

theorem step5820 : Forces 14 118 9 [1,2,0,0,0,0,7,0,0,6,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step2445 : Forces 14 118 8 [1,2,0,0,0,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step5813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5814⟩, step5815⟩, step5816⟩, step5817⟩, True.intro⟩, step5818⟩, step5819⟩, True.intro⟩, step5820⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
