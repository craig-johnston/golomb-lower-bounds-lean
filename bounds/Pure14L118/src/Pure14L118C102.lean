import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25043 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step25044 : Forces 14 118 11 [1,6,10,8,0,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2aaa641cc3c62903146),(834,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step25045 : Forces 14 118 11 [1,6,0,8,10,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step46478 : Forces 14 118 12 [1,6,0,8,0,4,10,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46479 : Forces 14 118 12 [1,6,11,8,0,4,10,0,0,9,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46480 : Forces 14 118 12 [1,6,0,8,11,4,10,0,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b948389418420a34518828c2),(1,p 0xd9ab51554941c420c24418820c2)] ?_
  decide +kernel

theorem step46481 : Forces 14 118 12 [1,6,0,8,0,4,10,11,0,9,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46482 : Forces 14 118 12 [1,6,0,8,0,4,10,0,11,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad435692a520e290622394834518828c2),(435,p 0x366ad431692a4a0e25061e39482c418820c2),(434,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46483 : Forces 14 118 12 [1,6,0,8,0,4,10,0,0,9,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25046 : Forces 14 118 11 [1,6,0,8,0,4,10,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46479⟩, True.intro⟩, step46480⟩, True.intro⟩, True.intro⟩, step46481⟩, step46482⟩, True.intro⟩, step46483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25047 : Forces 14 118 11 [1,6,0,8,0,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46484 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step46485 : Forces 14 118 12 [1,6,11,8,0,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46486 : Forces 14 118 12 [1,6,0,8,11,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step85038 : Forces 14 118 13 [1,6,0,8,0,4,11,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85039 : Forces 14 118 13 [1,6,12,8,0,4,11,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85040 : Forces 14 118 13 [1,6,0,8,12,4,11,0,10,9,0,2,3] [] Required := by
  refine priced 82 [(3,p 0xd9ab50d5a4a94838a418420a34618830c2),(1,p 0xd9ab50d5a4a94838a418420a34418820c2),(2,p 0x6cd5a86ad254941c4a0c2c418820c2),(4,p 0x6cd5a85ad254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step85041 : Forces 14 118 13 [1,6,0,8,0,4,11,12,10,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step85042 : Forces 14 118 13 [1,6,0,8,0,4,11,0,10,9,12,2,3] [] Required := by
  refine priced 82 [(3,p 0x2a520e290622394834618830c2),(1,p 0x2a520e290622394834418820c2),(2,p 0x2a4a0e25061e39482c418820c2),(4,p 0x2a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step46487 : Forces 14 118 12 [1,6,0,8,0,4,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85039⟩, True.intro⟩, step85040⟩, True.intro⟩, True.intro⟩, step85041⟩, True.intro⟩, True.intro⟩, step85042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46488 : Forces 14 118 12 [1,6,0,8,0,4,0,11,10,9,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad4356918b41528e622394834618830c2),(555,p 0x1b356a16b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step46489 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25048 : Forces 14 118 11 [1,6,0,8,0,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step46484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46485⟩, True.intro⟩, step46486⟩, True.intro⟩, step46487⟩, step46488⟩, True.intro⟩, True.intro⟩, step46489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25049 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,9,10,2,3] [] Required := by
  refine priced 10001 [(698,p 0x1b55120e61e394824418820c2),(232,p 0x194d120e61e394824418820c2),(698,p 0x194d120e61e314824418820c2),(232,p 0x2689e39cc34529018c6),(233,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step13263 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25044⟩, True.intro⟩, step25045⟩, True.intro⟩, step25046⟩, step25047⟩, step25048⟩, True.intro⟩, step25049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25050 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step25051 : Forces 14 118 11 [1,6,10,8,0,4,0,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(833,p 0xdaaaa641cc3c62902946),(834,p 0x6d54d11ce61a3148),(833,p 0x154d3447398314a)] ?_
  decide +kernel

theorem step25052 : Forces 14 118 11 [1,6,0,8,10,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step25053 : Forces 14 118 11 [1,6,0,8,0,4,10,0,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25054 : Forces 14 118 11 [1,6,0,8,0,4,0,10,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x36a92941120e61e314824418820c2),(1666,p 0xa92948739c294a),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step85043 : Forces 14 118 13 [1,6,0,8,0,4,0,0,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step85044 : Forces 14 118 13 [1,6,12,8,0,4,0,0,10,0,9,2,3] [] Required := by
  refine priced 11 [(1,p 0x6ca524aa641cc3c62902946),(1,p 0x3652924d120e61e3148)] ?_
  decide +kernel

theorem step85045 : Forces 14 118 13 [1,6,0,8,12,4,0,0,10,0,9,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b35492a992730839439c834618830c2),(833,p 0x1b35492a992730839439c834418820c2)] ?_
  decide +kernel

theorem step85046 : Forces 14 118 13 [1,6,0,8,0,4,12,0,10,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e21061e314824418820c2),(1428,p 0x294a10840629418c6)] ?_
  decide +kernel

theorem step132082 : Forces 14 118 14 [1,6,0,8,0,4,0,12,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132083 : Forces 14 118 14 [1,6,13,8,0,4,0,12,10,0,9,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step173489 : Forces 14 118 16 [1,6,0,8,13,4,0,12,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173490 : Forces 14 118 16 [1,6,15,8,13,4,0,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step180579 : Forces 14 118 17 [1,6,0,8,13,4,15,12,10,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180580 : Forces 14 118 17 [1,6,16,8,13,4,15,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step180581 : Forces 14 118 17 [1,6,0,8,13,4,15,12,10,16,9,2,3] [] Required := by
  refine collision 6 8 9 12 27 ?_
  decide +kernel

theorem step173491 : Forces 14 118 16 [1,6,0,8,13,4,15,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step180579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173492 : Forces 14 118 16 [1,6,0,8,13,4,0,12,10,15,9,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step160242 : Forces 14 118 15 [1,6,0,8,13,4,0,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173491⟩, True.intro⟩, True.intro⟩, step173492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132084 : Forces 14 118 14 [1,6,0,8,13,4,0,12,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160242
  decide +kernel

theorem step173493 : Forces 14 118 16 [1,6,0,8,0,4,13,12,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173494 : Forces 14 118 16 [1,6,15,8,0,4,13,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step180582 : Forces 14 118 17 [1,6,0,8,15,4,13,12,10,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180583 : Forces 14 118 17 [1,6,16,8,15,4,13,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step180584 : Forces 14 118 17 [1,6,0,8,15,4,13,12,10,16,9,2,3] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step173495 : Forces 14 118 16 [1,6,0,8,15,4,13,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step180582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173496 : Forces 14 118 16 [1,6,0,8,0,4,13,12,10,15,9,2,3] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step160243 : Forces 14 118 15 [1,6,0,8,0,4,13,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173494⟩, True.intro⟩, step173495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132085 : Forces 14 118 14 [1,6,0,8,0,4,13,12,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160243
  decide +kernel

theorem step132086 : Forces 14 118 14 [1,6,0,8,0,4,0,12,10,13,9,2,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step85047 : Forces 14 118 13 [1,6,0,8,0,4,0,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step132082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132083⟩, True.intro⟩, step132084⟩, True.intro⟩, step132085⟩, True.intro⟩, True.intro⟩, step132086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85048 : Forces 14 118 13 [1,6,0,8,0,4,0,0,10,12,9,2,3] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step46490 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step85043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85044⟩, True.intro⟩, step85045⟩, True.intro⟩, step85046⟩, step85047⟩, True.intro⟩, step85048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25055 : Forces 14 118 11 [1,6,0,8,0,4,0,0,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46490
  decide +kernel

theorem step25056 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,10,9,2,3] [] Required := by
  refine priced 10001 [(698,p 0x1b55120e61e394824418820c2),(232,p 0x194d120e61e394824418820c2),(698,p 0x194d120e61e314824418820c2),(232,p 0x2689e39cc34529018c6),(233,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step13264 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25051⟩, True.intro⟩, step25052⟩, True.intro⟩, step25053⟩, step25054⟩, step25055⟩, step25056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13265 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step13266 : Forces 14 118 10 [1,6,9,0,8,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0xdb6daa992730839478c41862083102),(2353,p 0x6554d13c73982108),(2353,p 0xaa64210)] ?_
  decide +kernel

theorem step13267 : Forces 14 118 10 [1,6,0,9,8,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(215,p 0xdb6db6a94730939449c83c618830c2),(24,p 0xdb6db2992730839441c83c618830c2),(383,p 0xdb6db2992730839441c834618830c2),(24,p 0xdb6daa992730839441c834618830c2),(143,p 0xdb6daa990730839439c834518828c2),(144,p 0x6db55344839839ca24318818c2),(287,p 0x32aa689e39cc)] ?_
  decide +kernel

theorem step13268 : Forces 14 118 10 [1,6,0,0,8,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(465,p 0xdb6db2520e29061282913c618830c2),(233,p 0x6db553210710830d24318818c2),(465,p 0x6d9553210710830d24318818c2),(232,p 0xdaaa9084091c318818c2),(465,p 0x5d54c842018c6)] ?_
  decide +kernel

theorem step25057 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step46491 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46492 : Forces 14 118 12 [1,6,10,11,8,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46493 : Forces 14 118 12 [1,6,10,0,8,4,11,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36db66a50292714930949488e41862083102),(416,p 0xdb6a94940949c68a41842082102),(834,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step46494 : Forces 14 118 12 [1,6,10,0,8,4,0,9,11,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a94730939478c41862083102),(715,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step132087 : Forces 14 118 14 [1,6,10,0,8,4,0,9,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step132088 : Forces 14 118 14 [1,6,10,13,8,4,0,9,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132089 : Forces 14 118 14 [1,6,10,0,8,4,13,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step160244 : Forces 14 118 15 [1,6,10,0,8,4,0,9,13,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160245 : Forces 14 118 15 [1,6,10,14,8,4,0,9,13,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step173497 : Forces 14 118 16 [1,6,10,0,8,4,14,9,13,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173498 : Forces 14 118 16 [1,6,10,15,8,4,14,9,13,11,0,2,3] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step173499 : Forces 14 118 16 [1,6,10,0,8,4,14,9,13,11,15,2,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160246 : Forces 14 118 15 [1,6,10,0,8,4,14,9,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step173497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160247 : Forces 14 118 15 [1,6,10,0,8,4,0,9,13,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132090 : Forces 14 118 14 [1,6,10,0,8,4,0,9,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step160244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160245⟩, True.intro⟩, True.intro⟩, step160246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132091 : Forces 14 118 14 [1,6,10,0,8,4,0,9,0,11,13,2,3] [] Required := by
  refine priced 9998 [(588,p 0x6cc4a0992730839478c41862083102),(2353,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step85049 : Forces 14 118 13 [1,6,10,0,8,4,0,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132088⟩, True.intro⟩, True.intro⟩, step132089⟩, True.intro⟩, step132090⟩, True.intro⟩, step132091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46495 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step85049
  decide +kernel

theorem step46496 : Forces 14 118 12 [1,6,10,0,8,4,0,9,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25058 : Forces 14 118 11 [1,6,10,0,8,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46492⟩, True.intro⟩, True.intro⟩, step46493⟩, True.intro⟩, step46494⟩, step46495⟩, step46496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25059 : Forces 14 118 11 [1,6,0,10,8,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25060 : Forces 14 118 11 [1,6,0,0,8,4,10,9,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step25061 : Forces 14 118 11 [1,6,0,0,8,4,0,9,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step46497 : Forces 14 118 12 [1,6,0,0,8,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step132092 : Forces 14 118 14 [1,6,11,0,8,4,0,9,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step132093 : Forces 14 118 14 [1,6,11,13,8,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132094 : Forces 14 118 14 [1,6,11,0,8,4,13,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step160248 : Forces 14 118 15 [1,6,11,0,8,4,0,9,13,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160249 : Forces 14 118 15 [1,6,11,14,8,4,0,9,13,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step160250 : Forces 14 118 15 [1,6,11,0,8,4,14,9,13,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step160251 : Forces 14 118 15 [1,6,11,0,8,4,0,9,13,10,14,2,3] [] Required := by
  refine priced 17 [(1,p 0xa94730939478c41862083102),(1,p 0x2241cc1ce51a2106)] ?_
  decide +kernel

theorem step132095 : Forces 14 118 14 [1,6,11,0,8,4,0,9,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step160248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160249⟩, True.intro⟩, True.intro⟩, step160250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132096 : Forces 14 118 14 [1,6,11,0,8,4,0,9,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85050 : Forces 14 118 13 [1,6,11,0,8,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step132092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132093⟩, True.intro⟩, True.intro⟩, step132094⟩, True.intro⟩, step132095⟩, True.intro⟩, step132096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46498 : Forces 14 118 12 [1,6,11,0,8,4,0,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step85050
  decide +kernel

theorem step46499 : Forces 14 118 12 [1,6,0,11,8,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46500 : Forces 14 118 12 [1,6,0,0,8,4,11,9,0,10,0,2,3] [] Required := by
  refine priced 9998 [(485,p 0x366ad46cc4a0524e292612929134618830c2),(292,p 0xd9ab515292812938d2c418820c2),(582,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step46501 : Forces 14 118 12 [1,6,0,0,8,4,0,9,11,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46502 : Forces 14 118 12 [1,6,0,0,8,4,0,9,0,10,11,2,3] [] Required := by
  refine priced 5 [(1,p 0xa92941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step25062 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46498⟩, step46499⟩, True.intro⟩, True.intro⟩, step46500⟩, True.intro⟩, step46501⟩, True.intro⟩, step46502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25063 : Forces 14 118 11 [1,6,0,0,8,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step13269 : Forces 14 118 10 [1,6,0,0,8,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25058⟩, step25059⟩, True.intro⟩, True.intro⟩, step25060⟩, True.intro⟩, step25061⟩, step25062⟩, step25063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25064 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step25065 : Forces 14 118 11 [1,6,10,0,8,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(176,p 0x6db354936a94730939478e41862083102),(176,p 0x6db35492ea94730939478e41862083102),(177,p 0x6db35492ea94730939478c41862083102),(132,p 0x6db35492a992730839478c41862083102),(1057,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step25066 : Forces 14 118 11 [1,6,0,10,8,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step46503 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step46504 : Forces 14 118 12 [1,6,11,0,8,4,10,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step46505 : Forces 14 118 12 [1,6,0,11,8,4,10,0,9,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step46506 : Forces 14 118 12 [1,6,0,0,8,4,10,11,9,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x36d9aa48d520528e294614a2913c618830c2),(1,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step46507 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,11,0,2,3] [] Required := by
  refine priced 10000 [(563,p 0x366ad4356932520e290612828f34618830c2),(282,p 0x366ad435692a4a0e250610828f2c418820c2),(423,p 0x356b1084091c318818c2)] ?_
  decide +kernel

theorem step46508 : Forces 14 118 12 [1,6,0,0,8,4,10,0,9,0,11,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e250610828f34418820c2),(526,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step25067 : Forces 14 118 11 [1,6,0,0,8,4,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46504⟩, step46505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46506⟩, True.intro⟩, step46507⟩, step46508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25068 : Forces 14 118 11 [1,6,0,0,8,4,0,10,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25069 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,10,0,2,3] [] Required := by
  refine priced 9999 [(622,p 0x6cd5a86ad265528e612728f34618830c2),(125,p 0x6cd5a86ad255324e610728f34418820c2),(41,p 0x6cd5a862d24d11ce60e728d24318818c2),(166,p 0x3662d44d11ce60e728b1c318818c2),(291,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step25070 : Forces 14 118 11 [1,6,0,0,8,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step13270 : Forces 14 118 10 [1,6,0,0,8,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25065⟩, step25066⟩, True.intro⟩, True.intro⟩, step25067⟩, step25068⟩, True.intro⟩, step25069⟩, step25070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25071 : Forces 14 118 11 [1,6,0,0,8,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step46509 : Forces 14 118 12 [1,6,10,0,8,4,0,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step46510 : Forces 14 118 12 [1,6,10,11,8,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step46511 : Forces 14 118 12 [1,6,10,0,8,4,11,0,0,9,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step132097 : Forces 14 118 14 [1,6,10,0,8,4,0,11,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step132098 : Forces 14 118 14 [1,6,10,13,8,4,0,11,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132099 : Forces 14 118 14 [1,6,10,0,8,4,13,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step160252 : Forces 14 118 15 [1,6,10,0,8,4,0,11,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160253 : Forces 14 118 15 [1,6,10,14,8,4,0,11,13,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step173500 : Forces 14 118 16 [1,6,10,0,8,4,14,11,13,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173501 : Forces 14 118 16 [1,6,10,15,8,4,14,11,13,9,0,2,3] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step173502 : Forces 14 118 16 [1,6,10,0,8,4,14,11,13,9,15,2,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160254 : Forces 14 118 15 [1,6,10,0,8,4,14,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step173500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160255 : Forces 14 118 15 [1,6,10,0,8,4,0,11,13,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132100 : Forces 14 118 14 [1,6,10,0,8,4,0,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160253⟩, True.intro⟩, True.intro⟩, step160254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132101 : Forces 14 118 14 [1,6,10,0,8,4,0,11,0,9,13,2,3] [] Required := by
  refine priced 9998 [(588,p 0x6cc4a0992730839478c41862083102),(2353,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step85051 : Forces 14 118 13 [1,6,10,0,8,4,0,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132098⟩, True.intro⟩, True.intro⟩, step132099⟩, True.intro⟩, step132100⟩, True.intro⟩, step132101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46512 : Forces 14 118 12 [1,6,10,0,8,4,0,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step85051
  decide +kernel

theorem step46513 : Forces 14 118 12 [1,6,10,0,8,4,0,0,11,9,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366ad4356932a94730939478c41862083102),(715,p 0x1ab5913c73982108)] ?_
  decide +kernel

theorem step46514 : Forces 14 118 12 [1,6,10,0,8,4,0,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25072 : Forces 14 118 11 [1,6,10,0,8,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46510⟩, True.intro⟩, True.intro⟩, step46511⟩, step46512⟩, step46513⟩, True.intro⟩, step46514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25073 : Forces 14 118 11 [1,6,0,10,8,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step25074 : Forces 14 118 11 [1,6,0,0,8,4,10,0,0,9,0,2,3] [] Required := by
  refine priced 5000 [(263,p 0x6cd5a8dae520e290612828f34618830c2),(395,p 0x366ad4553210710830d24318818c2),(263,p 0x4c842018c6)] ?_
  decide +kernel

theorem step46515 : Forces 14 118 12 [1,6,0,0,8,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step132102 : Forces 14 118 14 [1,6,11,0,8,4,0,10,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step132103 : Forces 14 118 14 [1,6,11,13,8,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132104 : Forces 14 118 14 [1,6,11,0,8,4,13,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step160256 : Forces 14 118 15 [1,6,11,0,8,4,0,10,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160257 : Forces 14 118 15 [1,6,11,14,8,4,0,10,13,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step160258 : Forces 14 118 15 [1,6,11,0,8,4,14,10,13,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step160259 : Forces 14 118 15 [1,6,11,0,8,4,0,10,13,9,14,2,3] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step132105 : Forces 14 118 14 [1,6,11,0,8,4,0,10,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160257⟩, True.intro⟩, True.intro⟩, step160258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132106 : Forces 14 118 14 [1,6,11,0,8,4,0,10,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85052 : Forces 14 118 13 [1,6,11,0,8,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132103⟩, True.intro⟩, True.intro⟩, step132104⟩, True.intro⟩, step132105⟩, True.intro⟩, step132106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46516 : Forces 14 118 12 [1,6,11,0,8,4,0,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step85052
  decide +kernel

theorem step46517 : Forces 14 118 12 [1,6,0,11,8,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46518 : Forces 14 118 12 [1,6,0,0,8,4,11,10,0,9,0,2,3] [] Required := by
  refine priced 9998 [(485,p 0x366ad46cc4a0524e292612929134618830c2),(292,p 0xd9ab515292812938d2c418820c2),(582,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step46519 : Forces 14 118 12 [1,6,0,0,8,4,0,10,11,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46520 : Forces 14 118 12 [1,6,0,0,8,4,0,10,0,9,11,2,3] [] Required := by
  refine priced 5 [(1,p 0xa92941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step25075 : Forces 14 118 11 [1,6,0,0,8,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46516⟩, step46517⟩, True.intro⟩, True.intro⟩, step46518⟩, True.intro⟩, step46519⟩, True.intro⟩, step46520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25076 : Forces 14 118 11 [1,6,0,0,8,4,0,0,10,9,0,2,3] [] Required := by
  refine priced 5002 [(345,p 0x6cd5a86ad265528e612728f34618830c2),(115,p 0x366ad44d11ce60e728d1c318818c2),(172,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step25077 : Forces 14 118 11 [1,6,0,0,8,4,0,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step13271 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25072⟩, step25073⟩, True.intro⟩, True.intro⟩, step25074⟩, step25075⟩, step25076⟩, True.intro⟩, step25077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13272 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(488,p 0x6db55320e610728f34518828c2),(488,p 0x6d54d120e60e728d1c318818c2),(244,p 0x2a9a688e73091c318818c2),(975,p 0xaa698e73891c318818c2),(1951,p 0x55344739c2108)] ?_
  decide +kernel

theorem step6291 : Forces 14 118 9 [1,6,0,0,8,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13266⟩, step13267⟩, True.intro⟩, True.intro⟩, step13268⟩, step13269⟩, step13270⟩, step13271⟩, step13272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13273 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

end Pure14L118
