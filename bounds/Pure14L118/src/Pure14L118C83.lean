import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2628 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a505534472906962882),(2,p 0x36daa52504d13c62904922082),(2,p 0xdaa99294113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13111 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13112 : Forces 14 118 10 [1,7,9,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0xdb6a94941344f18a40a51852882942),(3,p 0xdb6a94941344d14a40a51852882942),(1,p 0x1b6d529282689a2948),(1,p 0x6d54c94a089e314a),(2,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step13113 : Forces 14 118 10 [1,7,0,4,9,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 9997 [(381,p 0xdb6d9894154c8314418834518828c2),(85,p 0xdb6c9494134c8314418834518828c2),(593,p 0xdb6c94941344831439882c518828c2),(127,p 0x6ad625291e318c)] ?_
  decide +kernel

theorem step24586 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step24587 : Forces 14 118 11 [1,7,10,4,0,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6d529282641cc3c62902946),(666,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148)] ?_
  decide +kernel

theorem step24588 : Forces 14 118 11 [1,7,0,4,10,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step45524 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45525 : Forces 14 118 12 [1,7,11,4,0,9,10,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step45526 : Forces 14 118 12 [1,7,0,4,11,9,10,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step84036 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84037 : Forces 14 118 13 [1,7,12,4,0,9,10,6,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step84038 : Forces 14 118 13 [1,7,0,4,12,9,10,6,11,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step84039 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad2356822414834618830c2),(555,p 0x1b356a1a314824418820c2)] ?_
  decide +kernel

theorem step84040 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45527 : Forces 14 118 12 [1,7,0,4,0,9,10,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84037⟩, True.intro⟩, step84038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84039⟩, step84040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45528 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step45529 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24589 : Forces 14 118 11 [1,7,0,4,0,9,10,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45525⟩, True.intro⟩, step45526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45527⟩, step45528⟩, step45529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45530 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45531 : Forces 14 118 12 [1,7,11,4,0,9,0,6,10,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6d9294914a41120e61a3148),(1,p 0x36a94a49120e61a3148)] ?_
  decide +kernel

theorem step45532 : Forces 14 118 12 [1,7,0,4,11,9,0,6,10,0,0,2,3] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step84041 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84042 : Forces 14 118 13 [1,7,12,4,0,9,11,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step84043 : Forces 14 118 13 [1,7,0,4,12,9,11,6,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step84044 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad2356822414834618830c2),(555,p 0x1b356a1a314824418820c2)] ?_
  decide +kernel

theorem step84045 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45533 : Forces 14 118 12 [1,7,0,4,0,9,11,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84042⟩, True.intro⟩, step84043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84044⟩, step84045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45534 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step45535 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step24590 : Forces 14 118 11 [1,7,0,4,0,9,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45531⟩, True.intro⟩, step45532⟩, True.intro⟩, step45533⟩, True.intro⟩, True.intro⟩, step45534⟩, step45535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24591 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394834518828c2),(1,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step45536 : Forces 14 118 12 [1,7,0,4,0,9,0,6,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step45537 : Forces 14 118 12 [1,7,11,4,0,9,0,6,0,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45538 : Forces 14 118 12 [1,7,0,4,11,9,0,6,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45539 : Forces 14 118 12 [1,7,0,4,0,9,11,6,0,0,10,2,3] [] Required := by
  refine priced 10005 [(455,p 0x1b6cc4a0524e252622414834518828c2),(909,p 0xdaa4a5025271e314824418820c2),(909,p 0x4a52)] ?_
  decide +kernel

theorem step131452 : Forces 14 118 14 [1,7,0,4,0,9,0,6,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131453 : Forces 14 118 14 [1,7,13,4,0,9,0,6,11,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step131454 : Forces 14 118 14 [1,7,0,4,13,9,0,6,11,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step160024 : Forces 14 118 15 [1,7,0,4,0,9,13,6,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160025 : Forces 14 118 15 [1,7,14,4,0,9,13,6,11,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step160026 : Forces 14 118 15 [1,7,0,4,14,9,13,6,11,0,10,2,3] [] Required := by
  refine priced 40 [(3,p 0xd9aa48d520528e34618830c2),(1,p 0x529424318818c2)] ?_
  decide +kernel

theorem step160027 : Forces 14 118 15 [1,7,0,4,0,9,13,6,11,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131455 : Forces 14 118 14 [1,7,0,4,0,9,13,6,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160025⟩, True.intro⟩, step160026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131456 : Forces 14 118 14 [1,7,0,4,0,9,0,6,11,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step84046 : Forces 14 118 13 [1,7,0,4,0,9,0,6,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131453⟩, True.intro⟩, step131454⟩, True.intro⟩, step131455⟩, True.intro⟩, True.intro⟩, step131456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45540 : Forces 14 118 12 [1,7,0,4,0,9,0,6,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84046
  decide +kernel

theorem step45541 : Forces 14 118 12 [1,7,0,4,0,9,0,6,0,11,10,2,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step24592 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45537⟩, True.intro⟩, step45538⟩, True.intro⟩, step45539⟩, True.intro⟩, step45540⟩, step45541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13114 : Forces 14 118 10 [1,7,0,4,0,9,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24587⟩, True.intro⟩, step24588⟩, True.intro⟩, step24589⟩, True.intro⟩, step24590⟩, step24591⟩, step24592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24593 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step24594 : Forces 14 118 11 [1,7,10,4,0,0,9,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x6db54a4a04a4e44f18a40a51852882942),(834,p 0xdb6a94940949c89a3148)] ?_
  decide +kernel

theorem step24595 : Forces 14 118 11 [1,7,0,4,10,0,9,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(368,p 0x6db6cb4a0524e4c8314418834518828c2),(367,p 0x6db6ca4a0524e4c8314398834518828c2),(294,p 0x6db5ca4a04a4e44731439882c518828c2),(221,p 0x1b5494a4318c),(294,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step45542 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45543 : Forces 14 118 12 [1,7,11,4,0,10,9,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step45544 : Forces 14 118 12 [1,7,0,4,11,10,9,6,0,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84047 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84048 : Forces 14 118 13 [1,7,12,4,0,10,9,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step84049 : Forces 14 118 13 [1,7,0,4,12,10,9,6,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step84050 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad2356822414834618830c2),(555,p 0x1b356a1a314824418820c2)] ?_
  decide +kernel

theorem step84051 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45545 : Forces 14 118 12 [1,7,0,4,0,10,9,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84048⟩, True.intro⟩, step84049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84050⟩, step84051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45546 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step84052 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step84053 : Forces 14 118 13 [1,7,12,4,0,10,9,6,0,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step84054 : Forces 14 118 13 [1,7,0,4,12,10,9,6,0,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step160028 : Forces 14 118 15 [1,7,0,4,0,10,9,6,12,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160029 : Forces 14 118 15 [1,7,14,4,0,10,9,6,12,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step160030 : Forces 14 118 15 [1,7,0,4,14,10,9,6,12,0,11,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step160031 : Forces 14 118 15 [1,7,0,4,0,10,9,6,12,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131457 : Forces 14 118 14 [1,7,0,4,0,10,9,6,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step160028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160029⟩, True.intro⟩, step160030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84055 : Forces 14 118 13 [1,7,0,4,0,10,9,6,12,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131457
  decide +kernel

theorem step84056 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,12,11,2,3] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step45547 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step84052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84053⟩, True.intro⟩, step84054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84055⟩, step84056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24596 : Forces 14 118 11 [1,7,0,4,0,10,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45543⟩, True.intro⟩, step45544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45545⟩, step45546⟩, step45547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45548 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45549 : Forces 14 118 12 [1,7,11,4,0,0,9,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step45550 : Forces 14 118 12 [1,7,0,4,11,0,9,6,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84057 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84058 : Forces 14 118 13 [1,7,12,4,0,11,9,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step84059 : Forces 14 118 13 [1,7,0,4,12,11,9,6,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step84060 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad2356822414834618830c2),(555,p 0x1b356a1a314824418820c2)] ?_
  decide +kernel

theorem step131458 : Forces 14 118 14 [1,7,0,4,0,11,9,6,10,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131459 : Forces 14 118 14 [1,7,13,4,0,11,9,6,10,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131460 : Forces 14 118 14 [1,7,0,4,13,11,9,6,10,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131461 : Forces 14 118 14 [1,7,0,4,0,11,9,6,10,13,12,2,3] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step84061 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step131458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131459⟩, True.intro⟩, step131460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45551 : Forces 14 118 12 [1,7,0,4,0,11,9,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84058⟩, True.intro⟩, step84059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84060⟩, step84061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45552 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,11,0,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1b356a1ab48c5a09a2414834518828c2),(416,p 0xd9ab50c5a499e39482c418820c2),(417,p 0x6cc5a889a31482c418820c2)] ?_
  decide +kernel

theorem step45553 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step24597 : Forces 14 118 11 [1,7,0,4,0,0,9,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45549⟩, True.intro⟩, step45550⟩, step45551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45552⟩, step45553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24598 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step24599 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step13115 : Forces 14 118 10 [1,7,0,4,0,0,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24594⟩, True.intro⟩, step24595⟩, step24596⟩, True.intro⟩, True.intro⟩, step24597⟩, step24598⟩, step24599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24600 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24601 : Forces 14 118 11 [1,7,10,4,0,0,0,6,9,0,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x1b64a52452904d13462902946),(370,p 0x1b64a52452904cf3462902946),(370,p 0x1b54a52452904cf3452902946),(371,p 0x1b54a524529044f3452902946),(741,p 0x6d52949227962948)] ?_
  decide +kernel

theorem step24602 : Forces 14 118 11 [1,7,0,4,10,0,0,6,9,0,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x6db35491aa4154c9314418834618830c2),(363,p 0x6db354916a4154c8314418834518828c2),(182,p 0x6db354916a4154c8314398834518828c2),(182,p 0x6db2d4914a41344731439882c518828c2),(364,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step45554 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45555 : Forces 14 118 12 [1,7,11,4,0,10,0,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step45556 : Forces 14 118 12 [1,7,0,4,11,10,0,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step84062 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84063 : Forces 14 118 13 [1,7,12,4,0,10,11,6,9,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a2948)] ?_
  decide +kernel

theorem step84064 : Forces 14 118 13 [1,7,0,4,12,10,11,6,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step84065 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step84066 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45557 : Forces 14 118 12 [1,7,0,4,0,10,11,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84063⟩, True.intro⟩, step84064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84065⟩, step84066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45558 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step84067 : Forces 14 118 13 [1,7,0,4,0,10,0,6,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step84068 : Forces 14 118 13 [1,7,12,4,0,10,0,6,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step84069 : Forces 14 118 13 [1,7,0,4,12,10,0,6,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step160032 : Forces 14 118 15 [1,7,0,4,0,10,12,6,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160033 : Forces 14 118 15 [1,7,14,4,0,10,12,6,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step160034 : Forces 14 118 15 [1,7,0,4,14,10,12,6,9,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step160035 : Forces 14 118 15 [1,7,0,4,0,10,12,6,9,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131462 : Forces 14 118 14 [1,7,0,4,0,10,12,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step160032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160033⟩, True.intro⟩, step160034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84070 : Forces 14 118 13 [1,7,0,4,0,10,12,6,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131462
  decide +kernel

theorem step84071 : Forces 14 118 13 [1,7,0,4,0,10,0,6,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45559 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step84067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84068⟩, True.intro⟩, step84069⟩, True.intro⟩, step84070⟩, True.intro⟩, True.intro⟩, step84071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24603 : Forces 14 118 11 [1,7,0,4,0,10,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45555⟩, True.intro⟩, step45556⟩, True.intro⟩, step45557⟩, True.intro⟩, True.intro⟩, step45558⟩, step45559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45560 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45561 : Forces 14 118 12 [1,7,11,4,0,0,10,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step45562 : Forces 14 118 12 [1,7,0,4,11,0,10,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step84072 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84073 : Forces 14 118 13 [1,7,12,4,0,11,10,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step84074 : Forces 14 118 13 [1,7,0,4,12,11,10,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step84075 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131463 : Forces 14 118 14 [1,7,0,4,0,11,10,6,9,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131464 : Forces 14 118 14 [1,7,13,4,0,11,10,6,9,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131465 : Forces 14 118 14 [1,7,0,4,13,11,10,6,9,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131466 : Forces 14 118 14 [1,7,0,4,0,11,10,6,9,13,12,2,3] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step84076 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step131463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131464⟩, True.intro⟩, step131465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45563 : Forces 14 118 12 [1,7,0,4,0,11,10,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84073⟩, True.intro⟩, step84074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84075⟩, step84076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45564 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step45565 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24604 : Forces 14 118 11 [1,7,0,4,0,0,10,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45561⟩, True.intro⟩, step45562⟩, step45563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45564⟩, step45565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24605 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,10,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a86ad22d682a9a2394834518828c2),(385,p 0x1b356a2689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step24606 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step13116 : Forces 14 118 10 [1,7,0,4,0,0,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24601⟩, True.intro⟩, step24602⟩, step24603⟩, step24604⟩, True.intro⟩, True.intro⟩, step24605⟩, step24606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13117 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,9,0,2,3] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step13118 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,0,9,2,3] [] Required := by
  refine priced 10000 [(377,p 0x6db35282a9a2414834518828c2),(189,p 0x6d529282689e31482c418820c2),(189,p 0x6d529282689a31482c418820c2),(188,p 0x6d525282689a31482c418820c2),(378,p 0x6d525282689a314824418820c2),(943,p 0x94a479a294a)] ?_
  decide +kernel

theorem step6224 : Forces 14 118 9 [1,7,0,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13112⟩, True.intro⟩, step13113⟩, step13114⟩, step13115⟩, True.intro⟩, step13116⟩, step13117⟩, step13118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2629 : Forces 14 118 8 [1,7,0,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6224
  decide +kernel

theorem step2630 : Forces 14 118 8 [1,0,7,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db2d282a9a2394818a3162882),(288,p 0x1b6d529282689e314814a3122082),(385,p 0xdb6a94941344f18a4122082),(288,p 0xdaaa9294113cd14a4122082),(96,p 0x36aa64a5044f18a50e1882)] ?_
  decide +kernel

theorem step2631 : Forces 14 118 8 [1,0,0,4,7,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db35282a992628831079a3082),(233,p 0x1b6db2d282a99062883106962882),(407,p 0x1b6db2d282a99062873106962882),(73,p 0x1b6db29282689062873106962882),(160,p 0x1b6d729282689062873105962882),(73,p 0x1b6d729282688e62873105962882),(102,p 0x36aa64a5044631848a1082),(58,p 0x356b12949118c60a1082),(102,p 0x356b12948f18c60a1082)] ?_
  decide +kernel

theorem step2632 : Forces 14 118 8 [1,0,0,4,0,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(86,p 0x1b6db35282a51cc4c929079a3082),(345,p 0x1b6db35282a51cc4c829069a3082),(86,p 0x1b6d729282649cc3c72905922082),(604,p 0x1b6d525282641cc3462904922082),(86,p 0x1b65525282641cc3462904922082),(86,p 0xc5ac4a521ce70a1082)] ?_
  decide +kernel

theorem step2633 : Forces 14 118 8 [1,0,0,4,0,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(543,p 0x1b6db31281493934482906962882),(327,p 0x1b6d529281293933c62905922082),(108,p 0x1b6d525281293913c62905922082),(218,p 0x1b65525281293913452904922082),(108,p 0xdaa992940f2c529048a1082)] ?_
  decide +kernel

theorem step2634 : Forces 14 118 8 [1,0,0,4,0,0,0,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(310,p 0x1b6cd5246a905534c82906962882),(310,p 0x1b6cd5246a905534472906962882),(233,p 0x1b64a52452904d13462904922082),(387,p 0xdaa52924d13462904922082),(78,p 0x1ab58f34529438a1082)] ?_
  decide +kernel

theorem step2635 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step2636 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,0,7,2,3] [] Required := by
  refine priced 9998 [(318,p 0xdb66a505534482906962882),(32,p 0xdb65a504d34472906962882),(860,p 0xdae4a504d13c62905922082),(32,p 0xaa64a5044d2c529048a1082),(191,p 0xaa64a503cd2c529048a1082),(32,p 0x2a4a523cd2c529038a1082),(127,p 0x2a4a523cd14a50a1082),(32,p 0x4a523cd14a50a1082),(605,p 0x12948f18c60a1082)] ?_
  decide +kernel

theorem step1386 : Forces 14 118 7 [1,0,0,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2629⟩, step2630⟩, True.intro⟩, step2631⟩, step2632⟩, step2633⟩, True.intro⟩, step2634⟩, step2635⟩, step2636⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
