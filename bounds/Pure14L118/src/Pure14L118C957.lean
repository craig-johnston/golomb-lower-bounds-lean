import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21969 : Forces 14 118 10 [1,7,0,0,0,6,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41048 : Forces 14 118 11 [1,7,9,0,0,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step41049 : Forces 14 118 11 [1,7,9,10,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x6cd5a8daea9473111ca40c51862883142),(811,p 0x1b356a2eaa641cc3c62902946),(270,p 0x1b356a2aaa641cc3c62902946),(541,p 0x9a239ce)] ?_
  decide +kernel

theorem step41050 : Forces 14 118 11 [1,7,9,0,10,6,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step41051 : Forces 14 118 11 [1,7,9,0,0,6,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step79092 : Forces 14 118 12 [1,7,9,0,0,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step127417 : Forces 14 118 13 [1,7,9,11,0,6,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step127418 : Forces 14 118 13 [1,7,9,11,12,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127419 : Forces 14 118 13 [1,7,9,11,0,6,12,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step127420 : Forces 14 118 13 [1,7,9,11,0,6,0,10,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127421 : Forces 14 118 13 [1,7,9,11,0,6,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79093 : Forces 14 118 12 [1,7,9,11,0,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127418⟩, True.intro⟩, step127419⟩, True.intro⟩, step127420⟩, True.intro⟩, step127421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79094 : Forces 14 118 12 [1,7,9,0,11,6,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step79095 : Forces 14 118 12 [1,7,9,0,0,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step79096 : Forces 14 118 12 [1,7,9,0,0,6,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step79097 : Forces 14 118 12 [1,7,9,0,0,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41052 : Forces 14 118 11 [1,7,9,0,0,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79093⟩, step79094⟩, True.intro⟩, step79095⟩, True.intro⟩, step79096⟩, True.intro⟩, step79097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79098 : Forces 14 118 12 [1,7,9,0,0,6,0,0,10,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step79099 : Forces 14 118 12 [1,7,9,11,0,6,0,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(256,p 0x366ad435692ea9473111ca40c51852882942),(513,p 0x366ad435692ea9273111ca40c51852882942),(257,p 0xd9ab50d5a4aaa49cc3c62902946)] ?_
  decide +kernel

theorem step79100 : Forces 14 118 12 [1,7,9,0,11,6,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step79101 : Forces 14 118 12 [1,7,9,0,0,6,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step79102 : Forces 14 118 12 [1,7,9,0,0,6,0,11,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step79103 : Forces 14 118 12 [1,7,9,0,0,6,0,0,10,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41053 : Forces 14 118 11 [1,7,9,0,0,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step79098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79099⟩, step79100⟩, True.intro⟩, step79101⟩, step79102⟩, True.intro⟩, True.intro⟩, step79103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41054 : Forces 14 118 11 [1,7,9,0,0,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step21970 : Forces 14 118 10 [1,7,9,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41049⟩, step41050⟩, True.intro⟩, step41051⟩, step41052⟩, step41053⟩, True.intro⟩, step41054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21971 : Forces 14 118 10 [1,7,0,9,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d528e622394834518828c2),(1,p 0xd9ab51555120e61e314824418820c2)] ?_
  decide +kernel

theorem step41055 : Forces 14 118 11 [1,7,0,0,9,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step79104 : Forces 14 118 12 [1,7,10,0,9,6,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step79105 : Forces 14 118 12 [1,7,10,11,9,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step79106 : Forces 14 118 12 [1,7,10,0,9,6,11,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step127422 : Forces 14 118 13 [1,7,10,0,9,6,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127423 : Forces 14 118 13 [1,7,10,12,9,6,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step127424 : Forces 14 118 13 [1,7,10,0,9,6,12,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step127425 : Forces 14 118 13 [1,7,10,0,9,6,0,11,12,4,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x1b356a1ab48d5a0a94730939478c41862083102),(75,p 0xd9ab50b5a488e73073942908)] ?_
  decide +kernel

theorem step127426 : Forces 14 118 13 [1,7,10,0,9,6,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79107 : Forces 14 118 12 [1,7,10,0,9,6,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127423⟩, True.intro⟩, True.intro⟩, step127424⟩, True.intro⟩, step127425⟩, True.intro⟩, step127426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79108 : Forces 14 118 12 [1,7,10,0,9,6,0,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79109 : Forces 14 118 12 [1,7,10,0,9,6,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41056 : Forces 14 118 11 [1,7,10,0,9,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79105⟩, True.intro⟩, True.intro⟩, step79106⟩, step79107⟩, step79108⟩, True.intro⟩, step79109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41057 : Forces 14 118 11 [1,7,0,10,9,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step79110 : Forces 14 118 12 [1,7,0,0,9,6,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step127427 : Forces 14 118 13 [1,7,11,0,9,6,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127428 : Forces 14 118 13 [1,7,11,12,9,6,10,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step158105 : Forces 14 118 14 [1,7,11,0,9,6,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158106 : Forces 14 118 14 [1,7,11,13,9,6,10,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step158107 : Forces 14 118 14 [1,7,11,0,9,6,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step158108 : Forces 14 118 14 [1,7,11,0,9,6,10,12,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127429 : Forces 14 118 13 [1,7,11,0,9,6,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158107⟩, True.intro⟩, step158108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127430 : Forces 14 118 13 [1,7,11,0,9,6,10,0,12,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127431 : Forces 14 118 13 [1,7,11,0,9,6,10,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step79111 : Forces 14 118 12 [1,7,11,0,9,6,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127429⟩, step127430⟩, True.intro⟩, step127431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79112 : Forces 14 118 12 [1,7,0,11,9,6,10,0,0,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0x366ad46d7290714830841442083c618830c2),(2,p 0x366ad46d72907128308414420834518828c2),(1,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(2,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step127432 : Forces 14 118 13 [1,7,0,0,9,6,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step158109 : Forces 14 118 14 [1,7,12,0,9,6,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158110 : Forces 14 118 14 [1,7,12,13,9,6,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step158111 : Forces 14 118 14 [1,7,12,0,9,6,10,11,13,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step158112 : Forces 14 118 14 [1,7,12,0,9,6,10,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step127433 : Forces 14 118 13 [1,7,12,0,9,6,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158111⟩, True.intro⟩, step158112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127434 : Forces 14 118 13 [1,7,0,12,9,6,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step127435 : Forces 14 118 13 [1,7,0,0,9,6,10,11,12,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127436 : Forces 14 118 13 [1,7,0,0,9,6,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step79113 : Forces 14 118 12 [1,7,0,0,9,6,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127433⟩, step127434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127435⟩, True.intro⟩, step127436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79114 : Forces 14 118 12 [1,7,0,0,9,6,10,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79115 : Forces 14 118 12 [1,7,0,0,9,6,10,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step41058 : Forces 14 118 11 [1,7,0,0,9,6,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79111⟩, step79112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79113⟩, step79114⟩, True.intro⟩, step79115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79116 : Forces 14 118 12 [1,7,0,0,9,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127437 : Forces 14 118 13 [1,7,11,0,9,6,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127438 : Forces 14 118 13 [1,7,11,12,9,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127439 : Forces 14 118 13 [1,7,11,0,9,6,12,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step127440 : Forces 14 118 13 [1,7,11,0,9,6,0,10,12,4,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x1b356a1ab48d5a0a94730939478c41862083102),(75,p 0xd9ab50b5a488e73073942908)] ?_
  decide +kernel

theorem step127441 : Forces 14 118 13 [1,7,11,0,9,6,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step79117 : Forces 14 118 12 [1,7,11,0,9,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127438⟩, True.intro⟩, True.intro⟩, step127439⟩, True.intro⟩, step127440⟩, True.intro⟩, step127441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79118 : Forces 14 118 12 [1,7,0,11,9,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 68 [(1,p 0x366ad46cb4a0a94730839441c83c618830c2),(4,p 0x366ad46cb4a0a92730839439c834518828c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step127442 : Forces 14 118 13 [1,7,0,0,9,6,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step158113 : Forces 14 118 14 [1,7,12,0,9,6,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158114 : Forces 14 118 14 [1,7,12,13,9,6,11,10,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step158115 : Forces 14 118 14 [1,7,12,0,9,6,11,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158116 : Forces 14 118 14 [1,7,12,0,9,6,11,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step127443 : Forces 14 118 13 [1,7,12,0,9,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158115⟩, True.intro⟩, step158116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127444 : Forces 14 118 13 [1,7,0,12,9,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step127445 : Forces 14 118 13 [1,7,0,0,9,6,11,10,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step127446 : Forces 14 118 13 [1,7,0,0,9,6,11,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step79119 : Forces 14 118 12 [1,7,0,0,9,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127443⟩, step127444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127445⟩, True.intro⟩, step127446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79120 : Forces 14 118 12 [1,7,0,0,9,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79121 : Forces 14 118 12 [1,7,0,0,9,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step41059 : Forces 14 118 11 [1,7,0,0,9,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79117⟩, step79118⟩, True.intro⟩, True.intro⟩, step79119⟩, True.intro⟩, step79120⟩, True.intro⟩, step79121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41060 : Forces 14 118 11 [1,7,0,0,9,6,0,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x6cd5a86ad26d528e612728f34618830c2),(322,p 0x6cd5a86ad25d528e610728f34518828c2),(323,p 0x6cd5a86ad255320e60e728d2c418820c2),(645,p 0x739c18c6)] ?_
  decide +kernel

theorem step41061 : Forces 14 118 11 [1,7,0,0,9,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21972 : Forces 14 118 10 [1,7,0,0,9,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41056⟩, step41057⟩, True.intro⟩, True.intro⟩, step41058⟩, step41059⟩, step41060⟩, True.intro⟩, step41061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41062 : Forces 14 118 11 [1,7,0,0,0,6,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step79122 : Forces 14 118 12 [1,7,10,0,0,6,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step79123 : Forces 14 118 12 [1,7,10,11,0,6,9,0,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step79124 : Forces 14 118 12 [1,7,10,0,11,6,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step127447 : Forces 14 118 13 [1,7,10,0,0,6,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127448 : Forces 14 118 13 [1,7,10,12,0,6,9,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x1b356a36525029271493111ca40c51852882942),(953,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step127449 : Forces 14 118 13 [1,7,10,0,12,6,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step127450 : Forces 14 118 13 [1,7,10,0,0,6,9,11,12,4,0,3,2] [] Required := by
  refine priced 50 [(4,p 0x6cd5a86ad22d682278c41852082902),(1,p 0x6cd5a86ad22d682268841842082102)] ?_
  decide +kernel

theorem step127451 : Forces 14 118 13 [1,7,10,0,0,6,9,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79125 : Forces 14 118 12 [1,7,10,0,0,6,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127448⟩, step127449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127450⟩, True.intro⟩, step127451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79126 : Forces 14 118 12 [1,7,10,0,0,6,9,0,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79127 : Forces 14 118 12 [1,7,10,0,0,6,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41063 : Forces 14 118 11 [1,7,10,0,0,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79123⟩, step79124⟩, True.intro⟩, True.intro⟩, step79125⟩, step79126⟩, True.intro⟩, step79127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41064 : Forces 14 118 11 [1,7,0,10,0,6,9,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step79128 : Forces 14 118 12 [1,7,0,0,10,6,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step127452 : Forces 14 118 13 [1,7,11,0,10,6,9,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127453 : Forces 14 118 13 [1,7,11,12,10,6,9,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step158117 : Forces 14 118 14 [1,7,11,0,10,6,9,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158118 : Forces 14 118 14 [1,7,11,13,10,6,9,12,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step158119 : Forces 14 118 14 [1,7,11,0,10,6,9,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step158120 : Forces 14 118 14 [1,7,11,0,10,6,9,12,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127454 : Forces 14 118 13 [1,7,11,0,10,6,9,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158119⟩, True.intro⟩, step158120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127455 : Forces 14 118 13 [1,7,11,0,10,6,9,0,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127456 : Forces 14 118 13 [1,7,11,0,10,6,9,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step79129 : Forces 14 118 12 [1,7,11,0,10,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127454⟩, step127455⟩, True.intro⟩, step127456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79130 : Forces 14 118 12 [1,7,0,11,10,6,9,0,0,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0x366ad46d7290714830841442083c618830c2),(2,p 0x366ad46d72907128308414420834518828c2),(1,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(2,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step127457 : Forces 14 118 13 [1,7,0,0,10,6,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127458 : Forces 14 118 13 [1,7,12,0,10,6,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step127459 : Forces 14 118 13 [1,7,0,12,10,6,9,11,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b352814938a4984a4a3c618830c2),(416,p 0x366ad454a4a04a4e2c418820c2),(417,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127460 : Forces 14 118 13 [1,7,0,0,10,6,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127461 : Forces 14 118 13 [1,7,0,0,10,6,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step79131 : Forces 14 118 12 [1,7,0,0,10,6,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127458⟩, step127459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127460⟩, True.intro⟩, step127461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79132 : Forces 14 118 12 [1,7,0,0,10,6,9,0,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79133 : Forces 14 118 12 [1,7,0,0,10,6,9,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step41065 : Forces 14 118 11 [1,7,0,0,10,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79129⟩, step79130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79131⟩, step79132⟩, True.intro⟩, step79133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79134 : Forces 14 118 12 [1,7,0,0,0,6,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step79135 : Forces 14 118 12 [1,7,11,0,0,6,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step127462 : Forces 14 118 13 [1,7,0,11,0,6,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127463 : Forces 14 118 13 [1,7,12,11,0,6,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127464 : Forces 14 118 13 [1,7,0,11,12,6,9,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8d94940a49c524c34518828c2),(333,p 0x1b356a2a525024418820c2),(333,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127465 : Forces 14 118 13 [1,7,0,11,0,6,9,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step127466 : Forces 14 118 13 [1,7,0,11,0,6,9,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step79136 : Forces 14 118 12 [1,7,0,11,0,6,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127463⟩, True.intro⟩, step127464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127465⟩, True.intro⟩, step127466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127467 : Forces 14 118 13 [1,7,0,0,11,6,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127468 : Forces 14 118 13 [1,7,12,0,11,6,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127469 : Forces 14 118 13 [1,7,0,12,11,6,9,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8d94940a49c524c34518828c2),(333,p 0x1b356a2a525024418820c2),(333,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127470 : Forces 14 118 13 [1,7,0,0,11,6,9,10,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step127471 : Forces 14 118 13 [1,7,0,0,11,6,9,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79137 : Forces 14 118 12 [1,7,0,0,11,6,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127468⟩, step127469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127470⟩, True.intro⟩, step127471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79138 : Forces 14 118 12 [1,7,0,0,0,6,9,10,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79139 : Forces 14 118 12 [1,7,0,0,0,6,9,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step41066 : Forces 14 118 11 [1,7,0,0,0,6,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79135⟩, step79136⟩, step79137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79138⟩, True.intro⟩, step79139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41067 : Forces 14 118 11 [1,7,0,0,0,6,9,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step41068 : Forces 14 118 11 [1,7,0,0,0,6,9,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step21973 : Forces 14 118 10 [1,7,0,0,0,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41063⟩, step41064⟩, step41065⟩, True.intro⟩, True.intro⟩, step41066⟩, step41067⟩, True.intro⟩, step41068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41069 : Forces 14 118 11 [1,7,0,0,0,6,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step79140 : Forces 14 118 12 [1,7,10,0,0,6,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step127472 : Forces 14 118 13 [1,7,10,11,0,6,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step127473 : Forces 14 118 13 [1,7,10,11,12,6,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step127474 : Forces 14 118 13 [1,7,10,11,0,6,12,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step127475 : Forces 14 118 13 [1,7,10,11,0,6,0,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step127476 : Forces 14 118 13 [1,7,10,11,0,6,0,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79141 : Forces 14 118 12 [1,7,10,11,0,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127473⟩, True.intro⟩, step127474⟩, True.intro⟩, step127475⟩, True.intro⟩, step127476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79142 : Forces 14 118 12 [1,7,10,0,11,6,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step79143 : Forces 14 118 12 [1,7,10,0,0,6,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step79144 : Forces 14 118 12 [1,7,10,0,0,6,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step79145 : Forces 14 118 12 [1,7,10,0,0,6,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41070 : Forces 14 118 11 [1,7,10,0,0,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79141⟩, step79142⟩, True.intro⟩, step79143⟩, True.intro⟩, step79144⟩, True.intro⟩, step79145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41071 : Forces 14 118 11 [1,7,0,10,0,6,0,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79146 : Forces 14 118 12 [1,7,0,0,10,6,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127477 : Forces 14 118 13 [1,7,11,0,10,6,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127478 : Forces 14 118 13 [1,7,11,12,10,6,0,9,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127479 : Forces 14 118 13 [1,7,11,0,10,6,12,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step127480 : Forces 14 118 13 [1,7,11,0,10,6,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127481 : Forces 14 118 13 [1,7,11,0,10,6,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step79147 : Forces 14 118 12 [1,7,11,0,10,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127478⟩, True.intro⟩, True.intro⟩, step127479⟩, True.intro⟩, step127480⟩, True.intro⟩, step127481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79148 : Forces 14 118 12 [1,7,0,11,10,6,0,9,0,4,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step127482 : Forces 14 118 13 [1,7,0,0,10,6,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127483 : Forces 14 118 13 [1,7,12,0,10,6,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step127484 : Forces 14 118 13 [1,7,0,12,10,6,11,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b352814938a4984a4a3c618830c2),(416,p 0x366ad454a4a04a4e2c418820c2),(417,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127485 : Forces 14 118 13 [1,7,0,0,10,6,11,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127486 : Forces 14 118 13 [1,7,0,0,10,6,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step79149 : Forces 14 118 12 [1,7,0,0,10,6,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127483⟩, step127484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127485⟩, True.intro⟩, step127486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79150 : Forces 14 118 12 [1,7,0,0,10,6,0,9,11,4,0,3,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step79151 : Forces 14 118 12 [1,7,0,0,10,6,0,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step41072 : Forces 14 118 11 [1,7,0,0,10,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79147⟩, step79148⟩, True.intro⟩, True.intro⟩, step79149⟩, True.intro⟩, step79150⟩, True.intro⟩, step79151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79152 : Forces 14 118 12 [1,7,0,0,0,6,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step79153 : Forces 14 118 12 [1,7,11,0,0,6,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step127487 : Forces 14 118 13 [1,7,0,11,0,6,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127488 : Forces 14 118 13 [1,7,12,11,0,6,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127489 : Forces 14 118 13 [1,7,0,11,12,6,10,9,0,4,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127490 : Forces 14 118 13 [1,7,0,11,0,6,10,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127491 : Forces 14 118 13 [1,7,0,11,0,6,10,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step79154 : Forces 14 118 12 [1,7,0,11,0,6,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127488⟩, True.intro⟩, step127489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127490⟩, True.intro⟩, step127491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127492 : Forces 14 118 13 [1,7,0,0,11,6,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127493 : Forces 14 118 13 [1,7,12,0,11,6,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127494 : Forces 14 118 13 [1,7,0,12,11,6,10,9,0,4,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127495 : Forces 14 118 13 [1,7,0,0,11,6,10,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127496 : Forces 14 118 13 [1,7,0,0,11,6,10,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79155 : Forces 14 118 12 [1,7,0,0,11,6,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127493⟩, step127494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127495⟩, True.intro⟩, step127496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79156 : Forces 14 118 12 [1,7,0,0,0,6,10,9,11,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step79157 : Forces 14 118 12 [1,7,0,0,0,6,10,9,0,4,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step41073 : Forces 14 118 11 [1,7,0,0,0,6,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79153⟩, step79154⟩, step79155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79156⟩, True.intro⟩, step79157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41074 : Forces 14 118 11 [1,7,0,0,0,6,0,9,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step41075 : Forces 14 118 11 [1,7,0,0,0,6,0,9,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21974 : Forces 14 118 10 [1,7,0,0,0,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41070⟩, step41071⟩, step41072⟩, True.intro⟩, step41073⟩, True.intro⟩, step41074⟩, True.intro⟩, step41075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21975 : Forces 14 118 10 [1,7,0,0,0,6,0,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(690,p 0xd9ab50d5a4baa51cc44f34518828c2),(344,p 0xd9ab50d5a4aaa41cc3cd2c418820c2),(345,p 0x529418c6)] ?_
  decide +kernel

theorem step21976 : Forces 14 118 10 [1,7,0,0,0,6,0,0,0,4,9,3,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11813 : Forces 14 118 9 [1,7,0,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21970⟩, step21971⟩, step21972⟩, True.intro⟩, step21973⟩, step21974⟩, step21975⟩, True.intro⟩, step21976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4967 : Forces 14 118 8 [1,7,0,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11813
  decide +kernel

end Pure14L118
