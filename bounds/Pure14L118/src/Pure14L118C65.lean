import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12900 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,8,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12901 : Forces 14 118 10 [1,3,9,0,0,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 10003 [(313,p 0xd9ab51b5d524e62278c41862083102),(625,p 0xd9ab51755320e61e68841842082102),(312,p 0xd9ab51555320e61e68841842082102),(312,p 0x18b59544f1ce61a2108),(625,p 0x1344739c294a)] ?_
  decide +kernel

theorem step12902 : Forces 14 118 10 [1,3,0,9,0,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step12903 : Forces 14 118 10 [1,3,0,0,9,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 9999 [(523,p 0xd9ab51b65528e612728f34618830c2),(58,p 0xd9ab51b55524e610728f34518828c2),(233,p 0xd9ab51555120e60e728d24418820c2),(349,p 0xd9ab5154d120e60e728b24318818c2),(116,p 0xc5ac9a278e73091c318818c2)] ?_
  decide +kernel

theorem step24225 : Forces 14 118 11 [1,3,0,0,0,6,9,0,0,8,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step24226 : Forces 14 118 11 [1,3,10,0,0,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 9999 [(208,p 0x6cd5a8daa520e29062278c41862083102),(625,p 0x6cd5a8baa4a0e25061e68841842082102),(417,p 0x6cd5a8aaa4a0e21061e68841842082102),(208,p 0x18b59521081a2108),(834,p 0x16b59321081a2108)] ?_
  decide +kernel

theorem step24227 : Forces 14 118 11 [1,3,0,10,0,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45044 : Forces 14 118 12 [1,3,0,0,10,6,9,0,0,8,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step45045 : Forces 14 118 12 [1,3,11,0,10,6,9,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step45046 : Forces 14 118 12 [1,3,0,11,10,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 10001 [(233,p 0x1b356a36a94838a418420a3c618830c2),(465,p 0x1b356a32a928389418420a24418820c2),(581,p 0xd9ab51554941c420c24418820c2),(116,p 0xd9ab5154c841c420c24418820c2)] ?_
  decide +kernel

theorem step45047 : Forces 14 118 12 [1,3,0,0,10,6,9,11,0,8,0,2,5] [] Required := by
  refine priced 9998 [(485,p 0x366ad46cc4a0524e292612929134618830c2),(292,p 0xd9ab515292812938d2c418820c2),(582,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step45048 : Forces 14 118 12 [1,3,0,0,10,6,9,0,11,8,0,2,5] [] Required := by
  refine priced 10004 [(435,p 0x366ad4356932520e290612828f34618830c2),(145,p 0x366ad435692a520e250610828f34518828c2),(290,p 0x366ad435692a520e250610828f2c418820c2),(434,p 0x356b1084091c318818c2)] ?_
  decide +kernel

theorem step45049 : Forces 14 118 12 [1,3,0,0,10,6,9,0,0,8,11,2,5] [] Required := by
  refine priced 10 [(1,p 0x5d5250710830d24418820c2),(1,p 0x553210710830d24318818c2)] ?_
  decide +kernel

theorem step24228 : Forces 14 118 11 [1,3,0,0,10,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step45044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45045⟩, step45046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45047⟩, step45048⟩, True.intro⟩, step45049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24229 : Forces 14 118 11 [1,3,0,0,0,6,9,10,0,8,0,2,5] [] Required := by
  refine priced 9999 [(230,p 0x6cd5a8d98940a49c524c4cf34618830c2),(172,p 0x6cd5a8c94940a49c4a4c44d24418820c2),(977,p 0x366ad454a4a04a4e3cd24418820c2),(115,p 0x316b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step24230 : Forces 14 118 11 [1,3,0,0,0,6,9,0,10,8,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24231 : Forces 14 118 11 [1,3,0,0,0,6,9,0,0,8,10,2,5] [] Required := by
  refine priced 10002 [(517,p 0x1b5ca41c4a0c44f34518828c2),(62,p 0x1754941c420c44f2c518828c2),(27,p 0x1754941c420c3cd2c518828c2),(418,p 0x1754941c420c3cd24418820c2),(27,p 0xba64a0e3cd24418820c2),(10,p 0x9a6420e34d1c318818c2),(99,p 0x9a6420e34b1c318818c2),(285,p 0x9a6420e3491c318818c2),(79,p 0x4d321071a48e18c4),(10,p 0x4d121071648e18c4),(179,p 0x132108162108)] ?_
  decide +kernel

theorem step12904 : Forces 14 118 10 [1,3,0,0,0,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step24225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24226⟩, step24227⟩, step24228⟩, True.intro⟩, True.intro⟩, step24229⟩, step24230⟩, True.intro⟩, step24231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12905 : Forces 14 118 10 [1,3,0,0,0,6,0,9,0,8,0,2,5] [] Required := by
  refine priced 10002 [(175,p 0xd9ab51b35282a51cc4cf34618830c2),(176,p 0xd9ab51b31282a51cc4cf34618830c2),(877,p 0xd9ab51529282641cc3cd24418820c2),(176,p 0xd96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12906 : Forces 14 118 10 [1,3,0,0,0,6,0,0,9,8,0,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50c5a4aa641cc3cd24418820c2),(1,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12907 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,8,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6111 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step12900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12901⟩, step12902⟩, step12903⟩, True.intro⟩, step12904⟩, step12905⟩, step12906⟩, True.intro⟩, step12907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6112 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,0,8,2,5] [] Required := by
  refine priced 9998 [(199,p 0xdb6daa49cc4d134618830c2),(599,p 0xdb2aa641cc3cd24418820c2),(370,p 0xdaa9a241cc3cd24418820c2),(513,p 0xaa699e39cc3491c318818c2),(256,p 0x154d13c739869218c6),(627,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step6113 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,0,0,2,5] [8] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step6114 : Forces 14 118 9 [1,3,8,0,0,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(909,p 0x1b6db54a41c9a278a41852082902),(455,p 0x1b55344841c7962108),(454,p 0x1755344841c7962108)] ?_
  decide +kernel

theorem step6115 : Forces 14 118 9 [1,3,0,8,0,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 10002 [(556,p 0x1b6db54a41c9a239482c518828c2),(222,p 0x1b6d954941c9a239482c518828c2),(333,p 0x1b6d554941c89e314824418820c2),(167,p 0x1b6554c941c89a294824418820c2),(55,p 0x18b59321081a294a),(278,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step6116 : Forces 14 118 9 [1,3,0,0,8,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(588,p 0x1b6db54a41c990628f2c518828c2),(294,p 0x1b6d954a41c990628f2c518828c2),(294,p 0x1b6554c941c88e628b24318818c2),(295,p 0x6d54d121070e63091c318818c2)] ?_
  decide +kernel

theorem step12908 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step12909 : Forces 14 118 10 [1,3,9,0,0,8,6,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(238,p 0xdb6daa520e29062688e41872083902),(952,p 0xdb6aa64a0e21061e58841842082102),(715,p 0x6d555121071a2108),(476,p 0x154d12107162108),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step12910 : Forces 14 118 10 [1,3,0,9,0,8,6,0,0,0,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0xdb6dae520e250622394834518828c2),(227,p 0xdb6caa4a0e250622394824418820c2),(227,p 0xdb6aaa4a0e21061e314824418820c2),(455,p 0xdb2aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12911 : Forces 14 118 10 [1,3,0,0,9,8,6,0,0,0,0,2,5] [] Required := by
  refine priced 10001 [(800,p 0xdb6daa520e250610828f34518828c2),(133,p 0x6d9553250710830b1c318818c2),(267,p 0x6d9553210710830b1c318818c2),(133,p 0x6d5553210710830b1c318818c2),(134,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step12912 : Forces 14 118 10 [1,3,0,0,0,8,6,9,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step24232 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step24233 : Forces 14 118 11 [1,3,10,0,0,8,6,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step24234 : Forces 14 118 11 [1,3,0,10,0,8,6,0,9,0,0,2,5] [] Required := by
  refine priced 10006 [(152,p 0x6db354932520e29062641483c618830c2),(757,p 0x6db31492a4a0e25061e39482c418820c2),(152,p 0x6d929492a4a0e25061e314824418820c2),(303,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24235 : Forces 14 118 11 [1,3,0,0,10,8,6,0,9,0,0,2,5] [] Required := by
  refine priced 10001 [(571,p 0x6db35492a520e250612828f34518828c2),(286,p 0x6db35492a4a0e250610828f2c518828c2),(286,p 0x36c94a493210710830b1c318818c2),(286,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step24236 : Forces 14 118 11 [1,3,0,0,0,8,6,10,9,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24237 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,10,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24238 : Forces 14 118 11 [1,3,0,0,0,8,6,0,9,0,10,2,5] [] Required := by
  refine priced 10001 [(870,p 0x366a9254941c4a0c44f2c418820c2),(434,p 0x3252924c941c420c3cd24418820c2),(218,p 0x294a26420e3491c318818c2),(217,p 0xa52842103491c318818c2)] ?_
  decide +kernel

theorem step12913 : Forces 14 118 10 [1,3,0,0,0,8,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24233⟩, step24234⟩, step24235⟩, True.intro⟩, True.intro⟩, step24236⟩, True.intro⟩, step24237⟩, step24238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12914 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,9,0,2,5] [] Required := by
  refine priced 10001 [(664,p 0xd9ab51b54a41c4a0c44f2c518828c2),(37,p 0xd9ab51b54a41c4a0c44d24418820c2),(406,p 0xd9ab51554941c420c3cd24418820c2),(148,p 0xd98b5154c841c420c3cb24318818c2),(258,p 0xc5acaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step12915 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,0,9,2,5] [] Required := by
  refine priced 10002 [(870,p 0x6db54941c4a0c44f2c418820c2),(434,p 0x6554c841c420c3cd24418820c2),(435,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step6117 : Forces 14 118 9 [1,3,0,0,0,8,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12909⟩, step12910⟩, step12911⟩, True.intro⟩, True.intro⟩, step12912⟩, step12913⟩, step12914⟩, step12915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12916 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step12917 : Forces 14 118 10 [1,3,9,0,0,0,6,8,0,0,0,2,5] [] Required := by
  refine priced 9998 [(476,p 0xdb6a94940a49c9a268a41852082902),(714,p 0xdb6a94940949c89e68841842082102),(239,p 0x6554c94a07962108),(1190,p 0x6554c94a06962108),(238,p 0x1525291a294a)] ?_
  decide +kernel

theorem step12918 : Forces 14 118 10 [1,3,0,9,0,0,6,8,0,0,0,2,5] [] Required := by
  refine priced 10001 [(89,p 0xdb6d98940a49c9a239482c518828c2),(578,p 0xdb6c94940a49c9a239482c518828c2),(533,p 0xdb6a94940949c89e314824418820c2),(133,p 0xdb2a92940949c89a294824418820c2),(267,p 0x62d625291a294a)] ?_
  decide +kernel

theorem step12919 : Forces 14 118 10 [1,3,0,0,9,0,6,8,0,0,0,2,5] [] Required := by
  refine priced 40 [(1,p 0xdb6d96940a49c990628f2c518828c2),(2,p 0xdb6c94940a49c990628f2c518828c2),(1,p 0xdb6a94940949c88e628b24418820c2),(1,p 0xdb2a92940949c88e628b24318818c2),(1,p 0x6d54c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step12920 : Forces 14 118 10 [1,3,0,0,0,9,6,8,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step12921 : Forces 14 118 10 [1,3,0,0,0,0,6,8,9,0,0,2,5] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step12922 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,9,0,2,5] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step12923 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step6118 : Forces 14 118 9 [1,3,0,0,0,0,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12917⟩, step12918⟩, step12919⟩, step12920⟩, True.intro⟩, True.intro⟩, step12921⟩, step12922⟩, step12923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6119 : Forces 14 118 9 [1,3,0,0,0,0,6,0,8,0,0,2,5] [] Required := by
  refine priced 9998 [(739,p 0x1b6cd524a94839344f2c518828c2),(56,p 0x1b6cc524a94839344f2c418820c2),(57,p 0x1b6cc524a92839344d2c418820c2),(57,p 0x1b6cc524a9283933cd24418820c2),(227,p 0x1b64a52499283913cb24418820c2),(284,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step6120 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,8,0,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36a94839344f2c518828c2),(333,p 0x1b356a2aa9283913cd24418820c2),(222,p 0x1b356a2aa9283913cb24418820c2),(111,p 0x1b2d6a2a99083913c91c318818c2),(111,p 0x316b2a890838f3491c318818c2)] ?_
  decide +kernel

theorem step6121 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,0,8,2,5] [] Required := by
  refine priced 10000 [(909,p 0xdb6a94839344f2c518828c2),(455,p 0xaa6890838f2c91c318818c2),(454,p 0x154d121071e59218c6)] ?_
  decide +kernel

theorem step2560 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6114⟩, step6115⟩, step6116⟩, step6117⟩, True.intro⟩, step6118⟩, step6119⟩, step6120⟩, step6121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1365 : Forces 14 118 7 [1,3,0,0,0,0,6,0,0,0,0,2,5] [] Required := by
  refine advance 11 13 ?_ step2560
  decide +kernel

theorem step6122 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,0,0,2,5] [8] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6123 : Forces 14 118 9 [1,3,8,0,0,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(357,p 0x1b6d529282689e68a41852082902),(536,p 0x1b6d529282689e58a41842082102),(536,p 0x1b65529282689a58841842082102),(178,p 0x1b55325282279a2108),(357,p 0x1955325282269a2108),(357,p 0x1955325281e69a2108),(358,p 0x5494a479a294a),(714,p 0x1525291a294a)] ?_
  decide +kernel

theorem step12924 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step12925 : Forces 14 118 10 [1,3,9,8,0,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154d11ca40c51852882942),(2,p 0x1b6d529282689e3148),(2,p 0x6d54c94a089e314a)] ?_
  decide +kernel

theorem step12926 : Forces 14 118 10 [1,3,0,8,9,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 10001 [(215,p 0xdb6d9a94174c9314418834618830c2),(323,p 0xdb6d9894154c8314418834518828c2),(107,p 0xdb6c9694154c831441882c518828c2),(323,p 0xdb6a94941344831431882c518828c2),(107,p 0x1b553252822318c1c318818c2)] ?_
  decide +kernel

theorem step12927 : Forces 14 118 10 [1,3,0,8,0,9,0,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(351,p 0xdb6d9a941524e626414834618830c2),(88,p 0xdb6a94941324e61e314824418820c2),(701,p 0xdb6a94941320e61e314824418820c2),(176,p 0xdb2a92941320e61a314824418820c2),(88,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step24239 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step24240 : Forces 14 118 11 [1,3,10,8,0,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4d11ca40c51852882942),(2,p 0xdb6a94940949c89e3148),(2,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step24241 : Forces 14 118 11 [1,3,0,8,10,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(69,p 0x6db6cd4a0524e4c831441882c518828c2),(764,p 0x6db64b4a0524e4c831441882c518828c2),(209,p 0x6db54a4a04a4e44831431882c518828c2),(208,p 0x6d54c94a0318c1c318818c2),(417,p 0x5ad6)] ?_
  decide +kernel

theorem step24242 : Forces 14 118 11 [1,3,0,8,0,10,9,6,0,0,0,2,5] [] Required := by
  refine priced 10000 [(174,p 0x6db6cd4a05a4e292626494834618830c2),(87,p 0x6db54a4a04a4e25262239482c418820c2),(435,p 0x6db54a4a04a4e252622314824418820c2),(347,p 0x36daa525025271e314824418820c2),(435,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step24243 : Forces 14 118 11 [1,3,0,8,0,0,9,6,10,0,0,2,5] [] Required := by
  refine priced 80 [(2,p 0x6db354918a40a51c9a6414834518828c2),(3,p 0x6db354918a40a51c9a241482c518828c2),(2,p 0x36c94a48a52089e314824418820c2),(3,p 0x1b5ca52489a294824418820c2),(1,p 0x6ca52879629481c318818c2)] ?_
  decide +kernel

theorem step24244 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(57,p 0x6cd5a8d9a940b49caa6414834518828c2),(85,p 0x6cd5a8d9a940b49c9a239482c518828c2),(425,p 0x6cd5a8b96940a49c9a239482c518828c2),(85,p 0x6cd5a8b96940a49c8a231482c518828c2),(679,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step24245 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,0,10,2,5] [] Required := by
  refine priced 9999 [(392,p 0x36d98940a49c9a241482c518828c2),(784,p 0x36a94940949c89e314824418820c2),(589,p 0x154c94a079629481c318818c2),(196,p 0x25291a294a)] ?_
  decide +kernel

theorem step12928 : Forces 14 118 10 [1,3,0,8,0,0,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24240⟩, True.intro⟩, step24241⟩, step24242⟩, True.intro⟩, True.intro⟩, step24243⟩, step24244⟩, step24245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24246 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24247 : Forces 14 118 11 [1,3,10,8,0,0,0,6,9,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6db354916a4154d11ca40c51852882942),(2,p 0xdb6529229482689e3148),(2,p 0x6ca52889e314a)] ?_
  decide +kernel

theorem step24248 : Forces 14 118 11 [1,3,0,8,10,0,0,6,9,0,0,2,5] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step24249 : Forces 14 118 11 [1,3,0,8,0,10,0,6,9,0,0,2,5] [] Required := by
  refine priced 10004 [(366,p 0x6db35491aa41524e626414834618830c2),(122,p 0x6db35491aa41524e626414834518828c2),(732,p 0x6d9294914a41320e61a314824418820c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step24250 : Forces 14 118 11 [1,3,0,8,0,0,10,6,9,0,0,2,5] [] Required := by
  refine priced 10002 [(462,p 0x6db354918a40a51c9a6414834518828c2),(174,p 0x6db354918a40a51c9a239482c518828c2),(231,p 0x36c94a48a52089a314824418820c2),(405,p 0x1b5ca52489a294824418820c2),(115,p 0x316b1a294a)] ?_
  decide +kernel

theorem step24251 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step24252 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,0,10,2,5] [] Required := by
  refine priced 10003 [(741,p 0x366a9231482a9a239482c518828c2),(1111,p 0x294a2269629481c318818c2),(370,p 0x79a294a)] ?_
  decide +kernel

theorem step12929 : Forces 14 118 10 [1,3,0,8,0,0,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24247⟩, True.intro⟩, step24248⟩, step24249⟩, step24250⟩, True.intro⟩, True.intro⟩, step24251⟩, step24252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12930 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,9,0,2,5] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step12931 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,0,9,2,5] [] Required := by
  refine priced 10004 [(455,p 0x6db3128269a239482c518828c2),(454,p 0x6d529282689e31482c418820c2),(455,p 0x6d525282689a314824418820c2),(909,p 0x94a479a294a)] ?_
  decide +kernel

theorem step6124 : Forces 14 118 9 [1,3,0,8,0,0,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12925⟩, True.intro⟩, step12926⟩, step12927⟩, step12928⟩, True.intro⟩, step12929⟩, step12930⟩, step12931⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
