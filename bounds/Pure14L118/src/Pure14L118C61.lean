import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12812 : Forces 14 118 10 [1,5,0,0,0,0,8,0,0,2,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step12813 : Forces 14 118 10 [1,5,9,0,0,0,8,0,0,2,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0xd9ab51754a41c89e68a41842082102),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step12814 : Forces 14 118 10 [1,5,0,9,0,0,8,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step12815 : Forces 14 118 10 [1,5,0,0,9,0,8,0,0,2,0,4,3] [] Required := by
  refine priced 9997 [(588,p 0xd9ab51b54a41c890628f2c518828c2),(588,p 0xd9ab51954a41c890628d2c418820c2),(589,p 0x10840631818c6)] ?_
  decide +kernel

theorem step24085 : Forces 14 118 11 [1,5,0,0,0,9,8,0,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step24086 : Forces 14 118 11 [1,5,10,0,0,9,8,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e29062278c41852082902),(1,p 0x6cd5a8aaa420e21061e58841842082102)] ?_
  decide +kernel

theorem step24087 : Forces 14 118 11 [1,5,0,10,0,9,8,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44930 : Forces 14 118 12 [1,5,0,0,10,9,8,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step44931 : Forces 14 118 12 [1,5,11,0,10,9,8,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step44932 : Forces 14 118 12 [1,5,0,11,10,9,8,0,0,2,0,4,3] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a34618830c2),(1,p 0x1b356a36b94838a418420a34518828c2),(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(1,p 0x1b356a36a948388418420a2c418820c2),(1,p 0x1b356a2ea948388418420a2c418820c2),(3,p 0xd9ab51554841c420c24418820c2),(1,p 0xd9ab51554841c420c24318818c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step44933 : Forces 14 118 12 [1,5,0,0,10,9,8,11,0,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step44934 : Forces 14 118 12 [1,5,0,0,10,9,8,0,11,2,0,4,3] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250610828f34518828c2),(24,p 0x1b356a1ab495250710830b24318818c2)] ?_
  decide +kernel

theorem step44935 : Forces 14 118 12 [1,5,0,0,10,9,8,0,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step24088 : Forces 14 118 11 [1,5,0,0,10,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44931⟩, step44932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step44933⟩, step44934⟩, True.intro⟩, step44935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24089 : Forces 14 118 11 [1,5,0,0,0,9,8,10,0,2,0,4,3] [] Required := by
  refine priced 10000 [(500,p 0x6cd5a8d96940a49c524c44f34518828c2),(667,p 0x366ad454a4a04a4e3cd24418820c2),(166,p 0x1b356a2a52503cb24318818c2),(334,p 0x529418c6)] ?_
  decide +kernel

theorem step24090 : Forces 14 118 11 [1,5,0,0,0,9,8,0,10,2,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(167,p 0x6cd5a86ad25ca41c420c3cb24418820c2)] ?_
  decide +kernel

theorem step24091 : Forces 14 118 11 [1,5,0,0,0,9,8,0,0,2,10,4,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12816 : Forces 14 118 10 [1,5,0,0,0,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24086⟩, step24087⟩, step24088⟩, True.intro⟩, True.intro⟩, step24089⟩, step24090⟩, True.intro⟩, step24091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12817 : Forces 14 118 10 [1,5,0,0,0,0,8,9,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step12818 : Forces 14 118 10 [1,5,0,0,0,0,8,0,9,2,0,4,3] [] Required := by
  refine priced 10001 [(857,p 0xd9ab50d5a4a94839344f2c518828c2),(286,p 0xd9ab50c5a4a9483933cb24418820c2),(286,p 0x34529418c6),(285,p 0x631818c6)] ?_
  decide +kernel

theorem step12819 : Forces 14 118 10 [1,5,0,0,0,0,8,0,0,2,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step6082 : Forces 14 118 9 [1,5,0,0,0,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step12812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12813⟩, step12814⟩, step12815⟩, step12816⟩, True.intro⟩, step12817⟩, step12818⟩, True.intro⟩, step12819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12820 : Forces 14 118 10 [1,5,0,0,0,0,0,8,0,2,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12821 : Forces 14 118 10 [1,5,9,0,0,0,0,8,0,2,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0xd9ab51729282a89e68a41842082102),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step12822 : Forces 14 118 10 [1,5,0,9,0,0,0,8,0,2,0,4,3] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step24092 : Forces 14 118 11 [1,5,0,0,9,0,0,8,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24093 : Forces 14 118 11 [1,5,10,0,9,0,0,8,0,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94941544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step24094 : Forces 14 118 11 [1,5,0,10,9,0,0,8,0,2,0,4,3] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step44936 : Forces 14 118 12 [1,5,0,0,9,10,0,8,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83563 : Forces 14 118 13 [1,5,11,0,9,10,0,8,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83564 : Forces 14 118 13 [1,5,11,12,9,10,0,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step131201 : Forces 14 118 14 [1,5,11,0,9,10,12,8,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131202 : Forces 14 118 14 [1,5,11,13,9,10,12,8,0,2,0,4,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step131203 : Forces 14 118 14 [1,5,11,0,9,10,12,8,13,2,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step131204 : Forces 14 118 14 [1,5,11,0,9,10,12,8,0,2,13,4,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step83565 : Forces 14 118 13 [1,5,11,0,9,10,12,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131203⟩, True.intro⟩, step131204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83566 : Forces 14 118 13 [1,5,11,0,9,10,0,8,12,2,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83567 : Forces 14 118 13 [1,5,11,0,9,10,0,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44937 : Forces 14 118 12 [1,5,11,0,9,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83564⟩, True.intro⟩, True.intro⟩, step83565⟩, True.intro⟩, step83566⟩, True.intro⟩, step83567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44938 : Forces 14 118 12 [1,5,0,11,9,10,0,8,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44939 : Forces 14 118 12 [1,5,0,0,9,10,11,8,0,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step44940 : Forces 14 118 12 [1,5,0,0,9,10,0,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step44941 : Forces 14 118 12 [1,5,0,0,9,10,0,8,0,2,11,4,3] [] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24095 : Forces 14 118 11 [1,5,0,0,9,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44937⟩, step44938⟩, True.intro⟩, True.intro⟩, step44939⟩, True.intro⟩, step44940⟩, True.intro⟩, step44941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24096 : Forces 14 118 11 [1,5,0,0,9,0,10,8,0,2,0,4,3] [] Required := by
  refine priced 9998 [(435,p 0x6cd5a8c94940a49c890628d2c518828c2),(435,p 0x6cd5a8c94940a49c890628d2c418820c2),(434,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step24097 : Forces 14 118 11 [1,5,0,0,9,0,0,8,10,2,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step24098 : Forces 14 118 11 [1,5,0,0,9,0,0,8,0,2,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step12823 : Forces 14 118 10 [1,5,0,0,9,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24093⟩, step24094⟩, True.intro⟩, step24095⟩, step24096⟩, True.intro⟩, step24097⟩, True.intro⟩, step24098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24099 : Forces 14 118 11 [1,5,0,0,0,9,0,8,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24100 : Forces 14 118 11 [1,5,10,0,0,9,0,8,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941528e62278c41852082902),(1,p 0x6cd5a8a94941120e61e58841842082102)] ?_
  decide +kernel

theorem step24101 : Forces 14 118 11 [1,5,0,10,0,9,0,8,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394834518828c2),(1,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step44942 : Forces 14 118 12 [1,5,0,0,10,9,0,8,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83568 : Forces 14 118 13 [1,5,11,0,10,9,0,8,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83569 : Forces 14 118 13 [1,5,11,12,10,9,0,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step131205 : Forces 14 118 14 [1,5,11,0,10,9,12,8,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131206 : Forces 14 118 14 [1,5,11,13,10,9,12,8,0,2,0,4,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step131207 : Forces 14 118 14 [1,5,11,0,10,9,12,8,13,2,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131208 : Forces 14 118 14 [1,5,11,0,10,9,12,8,0,2,13,4,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step83570 : Forces 14 118 13 [1,5,11,0,10,9,12,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131207⟩, True.intro⟩, step131208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83571 : Forces 14 118 13 [1,5,11,0,10,9,0,8,12,2,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83572 : Forces 14 118 13 [1,5,11,0,10,9,0,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44943 : Forces 14 118 12 [1,5,11,0,10,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83569⟩, True.intro⟩, True.intro⟩, step83570⟩, True.intro⟩, step83571⟩, True.intro⟩, step83572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44944 : Forces 14 118 12 [1,5,0,11,10,9,0,8,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44945 : Forces 14 118 12 [1,5,0,0,10,9,11,8,0,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step44946 : Forces 14 118 12 [1,5,0,0,10,9,0,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step44947 : Forces 14 118 12 [1,5,0,0,10,9,0,8,0,2,11,4,3] [] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24102 : Forces 14 118 11 [1,5,0,0,10,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44943⟩, step44944⟩, True.intro⟩, True.intro⟩, step44945⟩, True.intro⟩, step44946⟩, True.intro⟩, step44947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24103 : Forces 14 118 11 [1,5,0,0,0,9,10,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(500,p 0x6cd5a8d96940a49c524c44f34518828c2),(667,p 0x366ad454a4a04a4e3cd24418820c2),(166,p 0x1b356a2a52503cb24318818c2),(334,p 0x529418c6)] ?_
  decide +kernel

theorem step24104 : Forces 14 118 11 [1,5,0,0,0,9,0,8,10,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step24105 : Forces 14 118 11 [1,5,0,0,0,9,0,8,0,2,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12824 : Forces 14 118 10 [1,5,0,0,0,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24100⟩, step24101⟩, step24102⟩, True.intro⟩, step24103⟩, True.intro⟩, step24104⟩, True.intro⟩, step24105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12825 : Forces 14 118 10 [1,5,0,0,0,0,9,8,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step12826 : Forces 14 118 10 [1,5,0,0,0,0,0,8,9,2,0,4,3] [] Required := by
  refine priced 10000 [(405,p 0xd9ab50d5a46ad05d54d134518828c2),(57,p 0xd9ab50d5a46ad055344f34518828c2),(347,p 0xd9ab50d5a45ad055344f34518828c2),(58,p 0xd9ab50d5a45ad04d134d2c418820c2)] ?_
  decide +kernel

theorem step12827 : Forces 14 118 10 [1,5,0,0,0,0,0,8,0,2,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6083 : Forces 14 118 9 [1,5,0,0,0,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step12820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12821⟩, step12822⟩, step12823⟩, step12824⟩, step12825⟩, True.intro⟩, step12826⟩, True.intro⟩, step12827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6084 : Forces 14 118 9 [1,5,0,0,0,0,0,0,8,2,0,4,3] [] Required := by
  refine priced 10001 [(135,p 0x1b356a1ab49955544f34518828c2),(676,p 0x1b356a1ab49755344f34518828c2),(135,p 0x1b356a1ab4975533cd2c418820c2),(135,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step6085 : Forces 14 118 9 [1,5,0,0,0,0,0,0,0,2,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

theorem step567 : Forces 14 118 6 [1,0,5,0,0,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 1000002 [(22222,p 0x366ad46d755544f1883162882),(51852,p 0x366ad46d555344d1883162882),(40741,p 0x366ad45554513cb1083122082),(11111,p 0x366ad45554513cb10830e1882),(7407,p 0x4d13cd14a50e1882),(22223,p 0x113cd14a50e1882)] ?_
  decide +kernel

theorem step568 : Forces 14 118 6 [1,0,0,5,0,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step569 : Forces 14 118 6 [1,0,0,0,5,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(192,p 0x366ad46d755320c51e69a3082),(577,p 0x366ad46d755320c51e6962882),(128,p 0x366ad455545120c51a58e1882),(257,p 0x366ad455544f1cc51638e1882),(513,p 0x44739c38a1082),(448,p 0xa1082)] ?_
  decide +kernel

theorem step570 : Forces 14 118 6 [1,0,0,0,0,5,0,0,0,2,0,4,3] [] Required := by
  refine priced 100 [(1,p 0x366ad46d954a39889e69a3082),(1,p 0x366ad46d754a39889e6962882),(3,p 0x366ad46d754939889e6962882),(1,p 0x366ad46d554939889e6962882),(1,p 0x366ad46d554839889a5922082),(1,p 0x366ad45d554839889a5922082),(3,p 0x366ad45554483987964922082),(1,p 0x366ad455544839879648e1882),(2,p 0x88e738529438a1082),(6,p 0xa1082)] ?_
  decide +kernel

theorem step571 : Forces 14 118 6 [1,0,0,0,0,0,5,0,0,2,0,4,3] [] Required := by
  refine priced 100 [(1,p 0x366ad46d929072a89e69a3082),(1,p 0x366ad46d729072a89e6962882),(3,p 0x366ad46d729072689e6962882),(1,p 0x366ad46d529072689e6962882),(1,p 0x366ad46d529072289a5922082),(1,p 0x366ad45d529072289a5922082),(3,p 0x366ad45552107227964922082),(1,p 0x366ad455521072279648e1882),(2,p 0x421034529438a1082),(6,p 0xa1082)] ?_
  decide +kernel

theorem step572 : Forces 14 118 6 [1,0,0,0,0,0,0,5,0,2,0,4,3] [] Required := by
  refine priced 9998 [(173,p 0x366ad46cd4a0aaa9a269a3082),(110,p 0x366ad46cd4a0aaa89a69a3082),(150,p 0x366ad464b4a0aa289a5962882),(79,p 0x366ad464b4a0aa289a5922082),(55,p 0x366ad45ca4a0aa289a5922082),(94,p 0x366ad45ca4a09a289a5922082),(237,p 0x366ad454a4a09a289a5922082),(47,p 0x366ad454a4a09a28965922082),(236,p 0x366ad454a4a09a27964922082),(63,p 0x366ad454a4a08a279648e1882),(587,p 0xa1082)] ?_
  decide +kernel

theorem step573 : Forces 14 118 6 [1,0,0,0,0,0,0,0,5,2,0,4,3] [] Required := by
  refine collision 8 10 11 13 7 ?_
  decide +kernel

theorem step574 : Forces 14 118 6 [1,0,0,0,0,0,0,0,0,2,5,4,3] [] Required := by
  refine collision 9 11 11 13 7 ?_
  decide +kernel

theorem step19 : Forces 14 118 3 [1,0,0,0,0,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10000 [(593,p 0x6db358b36dae9a689e5962882),(85,p 0x6db358b36bae9a679a5922082),(169,p 0x6db358b36baa9a679a4922082),(170,p 0x6db358b36ba69a279a4922082),(169,p 0x6db358b2e9a689e69648e1882),(424,p 0x6db358b2e9a689e69638e1882),(85,p 0x1b6cd62c9a679a59238a1082),(85,p 0x35ad0a1082)] ?_
  decide +kernel

theorem step120 : Forces 14 118 4 [1,0,0,0,0,0,0,0,0,0,0,2,0] [3] Required := by
  refine priced 58 [(4,p 0x6cd6b0db6daeaa689e6962882),(2,p 0x6cd6b0db6aaa9a279a4922082),(2,p 0x6cd6b0daa9a689e69238e1882),(3,p 0x1b35ac0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step575 : Forces 14 118 6 [1,3,0,0,0,0,0,0,0,0,0,2,0] [5] Required := by
  refine priced 58 [(4,p 0x366b586db6d755344f34518828c2),(2,p 0x366b586db5554d13cd24418820c2),(2,p 0x366b586d54d344f3491c318818c2),(3,p 0x366b58),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step576 : Forces 14 118 6 [1,3,5,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(30,p 0x1b35ac36db6daaaa678e41862083102),(31,p 0x1b35ac36db6baaaa678e41862083102),(427,p 0x1b35ac36db6aaa9a268c41852082902),(183,p 0x1b35ac36db2aa69a268c41852082902),(183,p 0x1b35ac36daaaa68a258a41842082102),(122,p 0x1b35ac36daaaa689e58a41842082102),(365,p 0x6cd6b0daeaa689e6922106),(244,p 0x6cd6b0daaaa689e6922106),(61,p 0x1b35ac2a9a279a294a),(366,p 0x6b5a)] ?_
  decide +kernel

theorem step577 : Forces 14 118 6 [1,3,0,5,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(417,p 0x1b35ac36db6caa9a2414834518828c2),(416,p 0x1b35ac36db2aa699e39482c418820c2),(417,p 0x1b35ac36caa9a689a31482c418820c2),(833,p 0x366b58)] ?_
  decide +kernel

theorem step578 : Forces 14 118 6 [1,3,0,0,5,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 9998 [(61,p 0x1b35ac36db6daa992628f34518828c2),(484,p 0x1b35ac36db6baa992628f34518828c2),(364,p 0x1b35ac36daeaa6890628d2c518828c2),(303,p 0x1b35ac36caa9a278e628b1c318818c2),(121,p 0x1b35ac36aa69a268c62891c318818c2),(61,p 0x6cd6b04210),(454,p 0x366b58)] ?_
  decide +kernel

theorem step579 : Forces 14 118 6 [1,3,0,0,0,5,0,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(65,p 0x1b35ac36db6daa51cc4d13c618830c2),(97,p 0x1b35ac36db6daa51cc4d134618830c2),(97,p 0x1b35ac36db6daa51cc4cf34618830c2),(65,p 0x1b35ac36db6baa51cc4cf34618830c2),(97,p 0x1b35ac36db6aa649cc44f34618830c2),(420,p 0x1b35ac36daeaa649cc3cd24418820c2),(195,p 0x1b35ac36daaaa641cc3cd24418820c2),(64,p 0x1b35ac36daa9a241cc3cd24418818c2),(292,p 0x1b35ac36aa689e39cc3491c318818c2),(3948,p 0x6b5a)] ?_
  decide +kernel

theorem step580 : Forces 14 118 6 [1,3,0,0,0,0,5,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(376,p 0x1b35ac36db6b94839344f2c518828c2),(422,p 0x1b35ac36db2a94839344f2c518828c2),(94,p 0x1b35ac36dae99283913cd24418820c2),(235,p 0x1b35ac36caa99283913cb24418820c2),(141,p 0x1b35ac36baa99083913c91c318818c2),(47,p 0x1b35ac36aa6990838f3491c318818c2),(93,p 0x6cd6b0daa990840f2c91c318818c2),(47,p 0x35ad16b5894a4318c),(1127,p 0x6b5a)] ?_
  decide +kernel

theorem step581 : Forces 14 118 6 [1,3,0,0,0,0,0,5,0,0,0,2,0] [] Required := by
  refine priced 9999 [(148,p 0x1b35ac36db66a505d54d134618830c2),(148,p 0x1b35ac36db6625055344f2c518828c2),(445,p 0x1b35ac36db252504d344d2c518828c2),(370,p 0x1b35ac36daa52504d13cd24418820c2),(222,p 0x1b35ac36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step582 : Forces 14 118 6 [1,3,0,0,0,0,0,0,5,0,0,2,0] [] Required := by
  refine priced 10003 [(80,p 0x1b35ac36d9aa49b5534cf34618830c2),(16,p 0x1b35ac36d9aa4975534cf34618830c2),(605,p 0x1b35ac36d9aa49755344f34518828c2),(127,p 0x1b35ac36d98a4954d33cd2c418820c2),(159,p 0x1b35ac36c96a4934d33cb24418820c2),(32,p 0x1b35ac36a94a4934cf34b24418820c2),(255,p 0x6cd6b0d94a51344f3491c318818c2),(1401,p 0x6b5a)] ?_
  decide +kernel

theorem step583 : Forces 14 118 6 [1,3,0,0,0,0,0,0,0,5,0,2,0] [] Required := by
  refine priced 10001 [(605,p 0x1b35ac366ad46d755344f34518828c2),(44,p 0x1b35ac366ad465755344d2c518828c2),(11,p 0x1b35ac366ad45d54d144d24418820c2),(19,p 0x1b35ac366ad45554d144d24418820c2),(450,p 0x1b35ac366ad45554d13cd24418820c2),(29,p 0x1b35ac366ad45554513cb1c318818c2),(11,p 0x1b35ac366ad45534513c91c318818c2),(107,p 0x366b5864b5a8aa689e314a1c318818c2),(11,p 0x366b5864b5a8aa289e314a1c318818c2),(67,p 0x366b582d6b2279a314a1c318818c2)] ?_
  decide +kernel

theorem step584 : Forces 14 118 6 [1,3,0,0,0,0,0,0,0,0,5,2,0] [] Required := by
  refine priced 9999 [(593,p 0x1b35ac1ad59b6d74d344f2c518828c2),(85,p 0x1b35ac1ad59b5d74d33cd2c418820c2),(169,p 0x1b35ac1ad59b5d54d33cd24418820c2),(170,p 0x1b35ac1ad59b5d34d13cd24418820c2),(169,p 0x1b35ac1ad5974d344f34b24318818c2),(424,p 0x1b35ac1ad5974d344f34b1c318818c2),(85,p 0xd9ad60d6ac9a679a59218c6),(85,p 0x6b5a)] ?_
  decide +kernel

theorem step1360 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,0,0,2,5] [6] Required := by
  refine priced 58 [(4,p 0x6db6d755344f34518828c2),(2,p 0x6db5554d13cd24418820c2),(2,p 0x6d54d344f3491c318818c2)] ?_
  decide +kernel

theorem step1361 : Forces 14 118 7 [1,3,6,0,0,0,0,0,0,0,0,2,5] [] Required := by
  refine priced 10004 [(76,p 0x36db6baaaa678e41862083102),(76,p 0x36db6baa9a268c41862083102),(113,p 0x36daeaa69a268c41852082902),(114,p 0x36daeaa689e68a41852082902),(757,p 0x36caeaa689e58a41842082102),(38,p 0x36baaaa689e58841842082102),(228,p 0x36baa9a279a58841842082102),(1287,p 0xbaa9a279a294a)] ?_
  decide +kernel

end Pure14L118
