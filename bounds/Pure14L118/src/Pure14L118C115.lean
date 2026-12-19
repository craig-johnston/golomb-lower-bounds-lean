import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2735 : Forces 14 118 8 [1,0,0,0,0,4,0,7,6,0,0,2,3] [] Required := by
  refine priced 10001 [(499,p 0x1b6cd5246a9054a3989a269a3082),(78,p 0x1b6cd5245a904c939879a5922082),(210,p 0x1b6ca52452904c939879a4922082),(473,p 0xdaa529244739869248e1882),(26,p 0x36529444739869238e1882),(236,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2736 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b54a39899e6962882),(578,p 0x1b356a1ab49754939889e6962882),(144,p 0x1b356a1ab49754939889a6962882),(116,p 0x1b356a1ab4954c83987964922082),(29,p 0x4cf1ce61238e1882),(433,p 0x739c38a1082)] ?_
  decide +kernel

theorem step2737 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994c939899e6962882),(790,p 0xd9aa4954c939879a5922082),(1579,p 0x44739c59238a1082)] ?_
  decide +kernel

theorem step2738 : Forces 14 118 8 [1,0,0,0,0,4,0,0,0,6,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13356 : Forces 14 118 10 [1,7,0,0,0,4,0,0,0,6,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step25374 : Forces 14 118 11 [1,7,9,0,0,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25375 : Forces 14 118 11 [1,7,9,10,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step47067 : Forces 14 118 12 [1,7,9,0,10,4,0,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step47068 : Forces 14 118 12 [1,7,9,11,10,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step85556 : Forces 14 118 13 [1,7,9,0,10,4,11,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85557 : Forces 14 118 13 [1,7,9,12,10,4,11,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step132306 : Forces 14 118 14 [1,7,9,0,10,4,11,12,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132307 : Forces 14 118 14 [1,7,9,13,10,4,11,12,0,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step132308 : Forces 14 118 14 [1,7,9,0,10,4,11,12,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step132309 : Forces 14 118 14 [1,7,9,0,10,4,11,12,0,6,13,2,3] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step85558 : Forces 14 118 13 [1,7,9,0,10,4,11,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132308⟩, True.intro⟩, step132309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85559 : Forces 14 118 13 [1,7,9,0,10,4,11,0,12,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab499290714830941478e41862083102),(2,p 0x18b5884202108),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step85560 : Forces 14 118 13 [1,7,9,0,10,4,11,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47069 : Forces 14 118 12 [1,7,9,0,10,4,11,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85558⟩, step85559⟩, True.intro⟩, step85560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85561 : Forces 14 118 13 [1,7,9,0,10,4,0,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85562 : Forces 14 118 13 [1,7,9,12,10,4,0,11,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85563 : Forces 14 118 13 [1,7,9,0,10,4,12,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85564 : Forces 14 118 13 [1,7,9,0,10,4,0,11,12,6,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85565 : Forces 14 118 13 [1,7,9,0,10,4,0,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47070 : Forces 14 118 12 [1,7,9,0,10,4,0,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85562⟩, True.intro⟩, True.intro⟩, step85563⟩, True.intro⟩, step85564⟩, True.intro⟩, step85565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47071 : Forces 14 118 12 [1,7,9,0,10,4,0,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47072 : Forces 14 118 12 [1,7,9,0,10,4,0,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25376 : Forces 14 118 11 [1,7,9,0,10,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47068⟩, True.intro⟩, True.intro⟩, step47069⟩, step47070⟩, step47071⟩, True.intro⟩, step47072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47073 : Forces 14 118 12 [1,7,9,0,0,4,10,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47074 : Forces 14 118 12 [1,7,9,11,0,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step85566 : Forces 14 118 13 [1,7,9,0,11,4,10,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85567 : Forces 14 118 13 [1,7,9,12,11,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step132310 : Forces 14 118 14 [1,7,9,0,11,4,10,12,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132311 : Forces 14 118 14 [1,7,9,13,11,4,10,12,0,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step132312 : Forces 14 118 14 [1,7,9,0,11,4,10,12,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step132313 : Forces 14 118 14 [1,7,9,0,11,4,10,12,0,6,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step85568 : Forces 14 118 13 [1,7,9,0,11,4,10,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132312⟩, True.intro⟩, step132313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132314 : Forces 14 118 14 [1,7,9,0,11,4,10,0,12,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132315 : Forces 14 118 14 [1,7,9,13,11,4,10,0,12,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step132316 : Forces 14 118 14 [1,7,9,0,11,4,10,13,12,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step132317 : Forces 14 118 14 [1,7,9,0,11,4,10,0,12,6,13,2,3] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step85569 : Forces 14 118 13 [1,7,9,0,11,4,10,0,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step132314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132316⟩, True.intro⟩, True.intro⟩, step132317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85570 : Forces 14 118 13 [1,7,9,0,11,4,10,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47075 : Forces 14 118 12 [1,7,9,0,11,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85568⟩, step85569⟩, True.intro⟩, step85570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85571 : Forces 14 118 13 [1,7,9,0,0,4,10,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85572 : Forces 14 118 13 [1,7,9,12,0,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step85573 : Forces 14 118 13 [1,7,9,0,12,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85574 : Forces 14 118 13 [1,7,9,0,0,4,10,11,12,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad22d682278c41852082902),(172,p 0x366ad435692268a41842082102)] ?_
  decide +kernel

theorem step85575 : Forces 14 118 13 [1,7,9,0,0,4,10,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47076 : Forces 14 118 12 [1,7,9,0,0,4,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85572⟩, step85573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85574⟩, True.intro⟩, step85575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47077 : Forces 14 118 12 [1,7,9,0,0,4,10,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47078 : Forces 14 118 12 [1,7,9,0,0,4,10,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25377 : Forces 14 118 11 [1,7,9,0,0,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47074⟩, step47075⟩, True.intro⟩, True.intro⟩, step47076⟩, step47077⟩, True.intro⟩, step47078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47079 : Forces 14 118 12 [1,7,9,0,0,4,0,10,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47080 : Forces 14 118 12 [1,7,9,11,0,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85576 : Forces 14 118 13 [1,7,9,0,11,4,0,10,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85577 : Forces 14 118 13 [1,7,9,12,11,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85578 : Forces 14 118 13 [1,7,9,0,11,4,12,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85579 : Forces 14 118 13 [1,7,9,0,11,4,0,10,12,6,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85580 : Forces 14 118 13 [1,7,9,0,11,4,0,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47081 : Forces 14 118 12 [1,7,9,0,11,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85577⟩, True.intro⟩, True.intro⟩, step85578⟩, True.intro⟩, step85579⟩, True.intro⟩, step85580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85581 : Forces 14 118 13 [1,7,9,0,0,4,11,10,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85582 : Forces 14 118 13 [1,7,9,12,0,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step85583 : Forces 14 118 13 [1,7,9,0,12,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85584 : Forces 14 118 13 [1,7,9,0,0,4,11,10,12,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad22d682278c41852082902),(172,p 0x366ad435692268a41842082102)] ?_
  decide +kernel

theorem step85585 : Forces 14 118 13 [1,7,9,0,0,4,11,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47082 : Forces 14 118 12 [1,7,9,0,0,4,11,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85582⟩, step85583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85584⟩, True.intro⟩, step85585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47083 : Forces 14 118 12 [1,7,9,0,0,4,0,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47084 : Forces 14 118 12 [1,7,9,0,0,4,0,10,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25378 : Forces 14 118 11 [1,7,9,0,0,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47080⟩, step47081⟩, True.intro⟩, step47082⟩, True.intro⟩, step47083⟩, True.intro⟩, step47084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25379 : Forces 14 118 11 [1,7,9,0,0,4,0,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step25380 : Forces 14 118 11 [1,7,9,0,0,4,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step13357 : Forces 14 118 10 [1,7,9,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step25374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25375⟩, step25376⟩, True.intro⟩, step25377⟩, step25378⟩, step25379⟩, True.intro⟩, step25380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13358 : Forces 14 118 10 [1,7,0,9,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step13359 : Forces 14 118 10 [1,7,0,0,9,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0xd9ab51b65528e612728f3c618830c2),(151,p 0xd9ab51b55320e610728d34418820c2),(606,p 0xd9ab51555120e60e728d24318818c2)] ?_
  decide +kernel

theorem step25381 : Forces 14 118 11 [1,7,0,0,0,4,9,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step47085 : Forces 14 118 12 [1,7,10,0,0,4,9,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47086 : Forces 14 118 12 [1,7,10,11,0,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step47087 : Forces 14 118 12 [1,7,10,0,11,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290714830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106)] ?_
  decide +kernel

theorem step85586 : Forces 14 118 13 [1,7,10,0,0,4,9,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85587 : Forces 14 118 13 [1,7,10,12,0,4,9,11,0,6,0,2,3] [] Required := by
  refine priced 10002 [(196,p 0x1b356a365250292714931320a40e51862883142),(1373,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step160417 : Forces 14 118 15 [1,7,10,0,12,4,9,11,0,6,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160418 : Forces 14 118 15 [1,7,10,14,12,4,9,11,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step160419 : Forces 14 118 15 [1,7,10,0,12,4,9,11,14,6,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step160420 : Forces 14 118 15 [1,7,10,0,12,4,9,11,0,6,14,2,3] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step132318 : Forces 14 118 14 [1,7,10,0,12,4,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step160417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160419⟩, True.intro⟩, step160420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85588 : Forces 14 118 13 [1,7,10,0,12,4,9,11,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132318
  decide +kernel

theorem step85589 : Forces 14 118 13 [1,7,10,0,0,4,9,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step85590 : Forces 14 118 13 [1,7,10,0,0,4,9,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47088 : Forces 14 118 12 [1,7,10,0,0,4,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85587⟩, step85588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85589⟩, True.intro⟩, step85590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47089 : Forces 14 118 12 [1,7,10,0,0,4,9,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47090 : Forces 14 118 12 [1,7,10,0,0,4,9,0,0,6,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25382 : Forces 14 118 11 [1,7,10,0,0,4,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47086⟩, step47087⟩, True.intro⟩, True.intro⟩, step47088⟩, step47089⟩, True.intro⟩, step47090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25383 : Forces 14 118 11 [1,7,0,10,0,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8daa520e250622394834518828c2),(435,p 0x6cd5a8caa4a0e25061e39482c418820c2),(434,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25384 : Forces 14 118 11 [1,7,0,0,10,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(182,p 0x6cd5a8dae520e29061282913c618830c2),(36,p 0x6cd5a8daa520e290610828f3c618830c2),(509,p 0x6cd5a8daa520e290610828f34418820c2),(546,p 0x366ad4553210710830d24318818c2)] ?_
  decide +kernel

theorem step25385 : Forces 14 118 11 [1,7,0,0,0,4,9,10,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25386 : Forces 14 118 11 [1,7,0,0,0,4,9,0,10,6,0,2,3] [] Required := by
  refine priced 99 [(1,p 0x6cd5a86ad254a41c520c4cf34518828c2),(5,p 0x6cd5a86ad254a41c520c44f34518828c2),(1,p 0x6cd5a86ad254a41c520c44f34418820c2),(4,p 0x6cd5a86ad254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step25387 : Forces 14 118 11 [1,7,0,0,0,4,9,0,0,6,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e3491c318818c2),(1,p 0x54842069218c6)] ?_
  decide +kernel

theorem step13360 : Forces 14 118 10 [1,7,0,0,0,4,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step25381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25382⟩, step25383⟩, step25384⟩, True.intro⟩, True.intro⟩, step25385⟩, step25386⟩, True.intro⟩, step25387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25388 : Forces 14 118 11 [1,7,0,0,0,4,0,9,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step47091 : Forces 14 118 12 [1,7,10,0,0,4,0,9,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47092 : Forces 14 118 12 [1,7,10,11,0,4,0,9,0,6,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step47093 : Forces 14 118 12 [1,7,10,0,11,4,0,9,0,6,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x366ad46cd4a0a94730939488e41862083102),(119,p 0x366ad46cd4a0a94730939478c41862083102),(318,p 0x366ad454a4a0890730739468841842082102),(396,p 0xd9ab51529282241cc1ce5162106)] ?_
  decide +kernel

theorem step85591 : Forces 14 118 13 [1,7,10,0,0,4,11,9,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85592 : Forces 14 118 13 [1,7,10,12,0,4,11,9,0,6,0,2,3] [] Required := by
  refine priced 10002 [(196,p 0x1b356a365250292714931320a40e51862883142),(1373,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step85593 : Forces 14 118 13 [1,7,10,0,12,4,11,9,0,6,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x1b356a366a50292714930a49488e41862083102),(667,p 0x6cd5a8a94940949c68841842082102),(333,p 0xd9ab5152928162106)] ?_
  decide +kernel

theorem step85594 : Forces 14 118 13 [1,7,10,0,0,4,11,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step85595 : Forces 14 118 13 [1,7,10,0,0,4,11,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47094 : Forces 14 118 12 [1,7,10,0,0,4,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85592⟩, step85593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85594⟩, True.intro⟩, step85595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47095 : Forces 14 118 12 [1,7,10,0,0,4,0,9,11,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47096 : Forces 14 118 12 [1,7,10,0,0,4,0,9,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step25389 : Forces 14 118 11 [1,7,10,0,0,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47092⟩, step47093⟩, True.intro⟩, step47094⟩, True.intro⟩, step47095⟩, True.intro⟩, step47096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25390 : Forces 14 118 11 [1,7,0,10,0,4,0,9,0,6,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step25391 : Forces 14 118 11 [1,7,0,0,10,4,0,9,0,6,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step25392 : Forces 14 118 11 [1,7,0,0,0,4,10,9,0,6,0,2,3] [] Required := by
  refine priced 9999 [(247,p 0x6cd5a8d9a940a49c524c5513c618830c2),(123,p 0x6cd5a8d94940a49c524c44f34418820c2),(741,p 0x366ad454a4a04a4e3cd24418820c2),(247,p 0x1b356a2a52503cb24318818c2)] ?_
  decide +kernel

theorem step25393 : Forces 14 118 11 [1,7,0,0,0,4,0,9,10,6,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25394 : Forces 14 118 11 [1,7,0,0,0,4,0,9,0,6,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13361 : Forces 14 118 10 [1,7,0,0,0,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step25388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25389⟩, step25390⟩, step25391⟩, True.intro⟩, step25392⟩, True.intro⟩, step25393⟩, True.intro⟩, step25394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13362 : Forces 14 118 10 [1,7,0,0,0,4,0,0,9,6,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0xd9ab50d5a4caa51cc4cf34618830c2),(345,p 0xd9ab50d5a4aaa49cc44f34418820c2),(344,p 0xd9ab50d5a4aa649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step13363 : Forces 14 118 10 [1,7,0,0,0,4,0,0,0,6,9,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x369a241cc3cd24418820c2),(667,p 0x2a8a239cc34b1c318818c2),(667,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step6334 : Forces 14 118 9 [1,7,0,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step13356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13357⟩, step13358⟩, step13359⟩, True.intro⟩, step13360⟩, step13361⟩, step13362⟩, True.intro⟩, step13363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2739 : Forces 14 118 8 [1,7,0,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6334
  decide +kernel

theorem step6335 : Forces 14 118 9 [1,0,7,0,0,4,0,0,0,6,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25395 : Forces 14 118 11 [1,8,7,0,0,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25396 : Forces 14 118 11 [1,8,7,10,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step25397 : Forces 14 118 11 [1,8,7,0,10,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10003 [(449,p 0x6cd5a8db6a94730939478e41862083102),(113,p 0x6cd5a8db2a94730839478e41862083102),(112,p 0x6cd5a8aaa890730739468a41842082102),(450,p 0x1b356a2a9a241cc1ce5162106)] ?_
  decide +kernel

theorem step47097 : Forces 14 118 12 [1,8,7,0,0,4,10,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47098 : Forces 14 118 12 [1,8,7,11,0,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step47099 : Forces 14 118 12 [1,8,7,0,11,4,10,0,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step85596 : Forces 14 118 13 [1,8,7,0,0,4,10,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85597 : Forces 14 118 13 [1,8,7,12,0,4,10,11,0,6,0,2,3] [] Required := by
  refine priced 10002 [(196,p 0x1b356a365250292714931320a40e51862883142),(1373,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step85598 : Forces 14 118 13 [1,8,7,0,12,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85599 : Forces 14 118 13 [1,8,7,0,0,4,10,11,12,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad22d682278c41852082902),(172,p 0x366ad435692268a41842082102)] ?_
  decide +kernel

theorem step85600 : Forces 14 118 13 [1,8,7,0,0,4,10,11,0,6,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47100 : Forces 14 118 12 [1,8,7,0,0,4,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step85596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85597⟩, step85598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85599⟩, True.intro⟩, step85600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47101 : Forces 14 118 12 [1,8,7,0,0,4,10,0,11,6,0,2,3] [] Required := by
  refine priced 10001 [(576,p 0x366ad435692a520e29062278c41852082902),(359,p 0x366ad435692a520e25062268a41842082102),(144,p 0x366ad435692a4a0e21061e68a41842082102),(144,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step47102 : Forces 14 118 12 [1,8,7,0,0,4,10,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25398 : Forces 14 118 11 [1,8,7,0,0,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47098⟩, step47099⟩, True.intro⟩, True.intro⟩, step47100⟩, step47101⟩, True.intro⟩, step47102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47103 : Forces 14 118 12 [1,8,7,0,0,4,0,10,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47104 : Forces 14 118 12 [1,8,7,11,0,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step47105 : Forces 14 118 12 [1,8,7,0,11,4,0,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step47106 : Forces 14 118 12 [1,8,7,0,0,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step47107 : Forces 14 118 12 [1,8,7,0,0,4,0,10,11,6,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step47108 : Forces 14 118 12 [1,8,7,0,0,4,0,10,0,6,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25399 : Forces 14 118 11 [1,8,7,0,0,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47104⟩, step47105⟩, True.intro⟩, step47106⟩, True.intro⟩, step47107⟩, True.intro⟩, step47108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25400 : Forces 14 118 11 [1,8,7,0,0,4,0,0,10,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25401 : Forces 14 118 11 [1,8,7,0,0,4,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13364 : Forces 14 118 10 [1,8,7,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step25395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25396⟩, step25397⟩, True.intro⟩, step25398⟩, step25399⟩, step25400⟩, True.intro⟩, step25401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6336 : Forces 14 118 9 [1,8,7,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13364
  decide +kernel

theorem step6337 : Forces 14 118 9 [1,0,7,8,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step6338 : Forces 14 118 9 [1,0,7,0,8,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(385,p 0xd9ab51b6d528e612728f1c831a3082),(256,p 0xd9ab51b55524e610728d1883162882),(128,p 0xd9ab51555120e610728d1483122082),(385,p 0xd9ab5154d120e60e728b10830e1882)] ?_
  decide +kernel

theorem step6339 : Forces 14 118 9 [1,0,7,0,0,4,8,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6340 : Forces 14 118 9 [1,0,7,0,0,4,0,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xd9ab51b35282a51cc4d11c831a3082),(238,p 0xd9ab51b35282a51cc4cf18831a3082),(555,p 0xd9ab51529282641cc3cd1083122082),(80,p 0xd9ab51529282241cc3cd1083122082),(238,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step6341 : Forces 14 118 9 [1,0,7,0,0,4,0,0,8,6,0,2,3] [] Required := by
  refine priced 10004 [(127,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(506,p 0xd9ab50d5a4baa49cc44f1883162882),(380,p 0xd9ab50d5a4aaa49cc3cd1483122082),(126,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step6342 : Forces 14 118 9 [1,0,7,0,0,4,0,0,0,6,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2740 : Forces 14 118 8 [1,0,7,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step6335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6336⟩, True.intro⟩, step6337⟩, step6338⟩, True.intro⟩, step6339⟩, step6340⟩, step6341⟩, True.intro⟩, step6342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2741 : Forces 14 118 8 [1,0,0,7,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step2742 : Forces 14 118 8 [1,0,0,0,7,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x1b356a36daa51cc24e51e79a3082),(555,p 0x1b356a2a9a241cc1ce51a48e1882),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step2743 : Forces 14 118 8 [1,0,0,0,0,4,7,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2744 : Forces 14 118 8 [1,0,0,0,0,4,0,7,0,6,0,2,3] [] Required := by
  refine priced 9998 [(347,p 0x1b356a366a5054a39899e69a3082),(70,p 0x1b356a2a52504c839889a4922082),(764,p 0x1b356a2a52504c839879a4922082),(69,p 0x1b356a2a52504c839879a48e1882),(69,p 0x1b356a2a525044839879648e1882),(278,p 0x529438a1082)] ?_
  decide +kernel

theorem step2745 : Forces 14 118 8 [1,0,0,0,0,4,0,0,7,6,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b54a39899e6962882),(578,p 0x1b356a1ab49754939889e6962882),(144,p 0x1b356a1ab49754939889a6962882),(116,p 0x1b356a1ab4954c83987964922082),(29,p 0x4cf1ce61238e1882),(433,p 0x739c38a1082)] ?_
  decide +kernel

theorem step2746 : Forces 14 118 8 [1,0,0,0,0,4,0,0,0,6,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d754939889e6962882),(2,p 0x5554c839879a4922082),(2,p 0x4d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1408 : Forces 14 118 7 [1,0,0,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step2738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2739⟩, step2740⟩, step2741⟩, step2742⟩, True.intro⟩, step2743⟩, step2744⟩, step2745⟩, True.intro⟩, step2746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1409 : Forces 14 118 7 [1,0,0,0,0,4,0,0,0,0,6,2,3] [] Required := by
  refine priced 10000 [(571,p 0x1b6d74c939889e6922082),(36,p 0x1b5d34c839879a6922082),(464,p 0x1b5d34c839879a4922082),(143,p 0x1b4d344839869a48e1882),(215,p 0x174d344739869238e1882),(71,p 0x154d344739869238e1882),(214,p 0x154d13c739869238a1082),(715,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step1410 : Forces 14 118 7 [1,0,0,0,0,0,4,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6db6d729072689e6962882),(2,p 0x6db55525072279a4922082),(2,p 0x6d54d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6343 : Forces 14 118 9 [1,6,0,0,0,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
