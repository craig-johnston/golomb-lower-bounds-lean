import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37548 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37549 : Forces 14 118 11 [1,6,10,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step37550 : Forces 14 118 11 [1,6,0,4,10,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step70666 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70667 : Forces 14 118 12 [1,6,11,4,0,9,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70668 : Forces 14 118 12 [1,6,0,4,11,9,10,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step70669 : Forces 14 118 12 [1,6,0,4,0,9,10,8,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step117247 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117248 : Forces 14 118 13 [1,6,12,4,0,9,10,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117249 : Forces 14 118 13 [1,6,0,4,12,9,10,8,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152256 : Forces 14 118 14 [1,6,0,4,0,9,10,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152257 : Forces 14 118 14 [1,6,13,4,0,9,10,8,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152258 : Forces 14 118 14 [1,6,0,4,13,9,10,8,12,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step152259 : Forces 14 118 14 [1,6,0,4,0,9,10,8,12,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117250 : Forces 14 118 13 [1,6,0,4,0,9,10,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152257⟩, True.intro⟩, step152258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152260 : Forces 14 118 14 [1,6,0,4,0,9,10,8,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152261 : Forces 14 118 14 [1,6,13,4,0,9,10,8,0,11,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152262 : Forces 14 118 14 [1,6,0,4,13,9,10,8,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152263 : Forces 14 118 14 [1,6,0,4,0,9,10,8,13,11,12,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117251 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step152260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152261⟩, True.intro⟩, step152262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70670 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117248⟩, True.intro⟩, step117249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117250⟩, True.intro⟩, step117251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117252 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117253 : Forces 14 118 13 [1,6,12,4,0,9,10,8,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117254 : Forces 14 118 13 [1,6,0,4,12,9,10,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152264 : Forces 14 118 14 [1,6,0,4,0,9,10,8,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152265 : Forces 14 118 14 [1,6,13,4,0,9,10,8,12,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step178489 : Forces 14 118 16 [1,6,0,4,13,9,10,8,12,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178490 : Forces 14 118 16 [1,6,15,4,13,9,10,8,12,0,11,3,2] [] Required := by
  refine collision 0 5 5 9 39 ?_
  decide +kernel

theorem step178491 : Forces 14 118 16 [1,6,0,4,13,9,10,8,12,15,11,3,2] [] Required := by
  refine collision 3 6 9 11 26 ?_
  decide +kernel

theorem step169443 : Forces 14 118 15 [1,6,0,4,13,9,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step178489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152266 : Forces 14 118 14 [1,6,0,4,13,9,10,8,12,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169443
  decide +kernel

theorem step152267 : Forces 14 118 14 [1,6,0,4,0,9,10,8,12,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step117255 : Forces 14 118 13 [1,6,0,4,0,9,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152265⟩, True.intro⟩, step152266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152268 : Forces 14 118 14 [1,6,0,4,0,9,10,8,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152269 : Forces 14 118 14 [1,6,13,4,0,9,10,8,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 11 23 ?_
  decide +kernel

theorem step152270 : Forces 14 118 14 [1,6,0,4,13,9,10,8,0,12,11,3,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step152271 : Forces 14 118 14 [1,6,0,4,0,9,10,8,13,12,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117256 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step152268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152269⟩, True.intro⟩, step152270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70671 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117253⟩, True.intro⟩, step117254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117255⟩, step117256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37551 : Forces 14 118 11 [1,6,0,4,0,9,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70667⟩, True.intro⟩, step70668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70669⟩, step70670⟩, step70671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70672 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70673 : Forces 14 118 12 [1,6,11,4,0,9,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70674 : Forces 14 118 12 [1,6,0,4,11,9,0,8,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117257 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117258 : Forces 14 118 13 [1,6,12,4,0,9,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117259 : Forces 14 118 13 [1,6,0,4,12,9,11,8,10,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db35491aa40a51c528c3c618830c2),(1,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step152272 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152273 : Forces 14 118 14 [1,6,13,4,0,9,11,8,10,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152274 : Forces 14 118 14 [1,6,0,4,13,9,11,8,10,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step152275 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step117260 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152273⟩, True.intro⟩, step152274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152276 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152277 : Forces 14 118 14 [1,6,13,4,0,9,11,8,10,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152278 : Forces 14 118 14 [1,6,0,4,13,9,11,8,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152279 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,13,12,3,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step117261 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step152276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152277⟩, True.intro⟩, step152278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70675 : Forces 14 118 12 [1,6,0,4,0,9,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117258⟩, True.intro⟩, step117259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117260⟩, step117261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117262 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117263 : Forces 14 118 13 [1,6,12,4,0,9,0,8,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117264 : Forces 14 118 13 [1,6,0,4,12,9,0,8,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step117265 : Forces 14 118 13 [1,6,0,4,0,9,12,8,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117266 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,11,12,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70676 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step117262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117263⟩, True.intro⟩, step117264⟩, True.intro⟩, step117265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117267 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117268 : Forces 14 118 13 [1,6,12,4,0,9,0,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117269 : Forces 14 118 13 [1,6,0,4,12,9,0,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152280 : Forces 14 118 14 [1,6,0,4,0,9,12,8,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152281 : Forces 14 118 14 [1,6,13,4,0,9,12,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step178492 : Forces 14 118 16 [1,6,0,4,13,9,12,8,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178493 : Forces 14 118 16 [1,6,15,4,13,9,12,8,10,0,11,3,2] [] Required := by
  refine collision 0 5 5 9 39 ?_
  decide +kernel

theorem step178494 : Forces 14 118 16 [1,6,0,4,13,9,12,8,10,15,11,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step169444 : Forces 14 118 15 [1,6,0,4,13,9,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step178492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152282 : Forces 14 118 14 [1,6,0,4,13,9,12,8,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169444
  decide +kernel

theorem step152283 : Forces 14 118 14 [1,6,0,4,0,9,12,8,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117270 : Forces 14 118 13 [1,6,0,4,0,9,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152281⟩, True.intro⟩, step152282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117271 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,12,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70677 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117268⟩, True.intro⟩, step117269⟩, True.intro⟩, step117270⟩, True.intro⟩, True.intro⟩, step117271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37552 : Forces 14 118 11 [1,6,0,4,0,9,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70673⟩, True.intro⟩, step70674⟩, True.intro⟩, step70675⟩, True.intro⟩, True.intro⟩, step70676⟩, step70677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70678 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70679 : Forces 14 118 12 [1,6,11,4,0,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70680 : Forces 14 118 12 [1,6,0,4,11,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step117272 : Forces 14 118 13 [1,6,0,4,0,9,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117273 : Forces 14 118 13 [1,6,12,4,0,9,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117274 : Forces 14 118 13 [1,6,0,4,12,9,11,8,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step117275 : Forces 14 118 13 [1,6,0,4,0,9,11,8,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step152284 : Forces 14 118 14 [1,6,0,4,0,9,11,8,0,10,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152285 : Forces 14 118 14 [1,6,13,4,0,9,11,8,0,10,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152286 : Forces 14 118 14 [1,6,0,4,13,9,11,8,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152287 : Forces 14 118 14 [1,6,0,4,0,9,11,8,13,10,12,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117276 : Forces 14 118 13 [1,6,0,4,0,9,11,8,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step152284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152285⟩, True.intro⟩, step152286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70681 : Forces 14 118 12 [1,6,0,4,0,9,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step117272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117273⟩, True.intro⟩, step117274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117275⟩, True.intro⟩, step117276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117277 : Forces 14 118 13 [1,6,0,4,0,9,0,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117278 : Forces 14 118 13 [1,6,12,4,0,9,0,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117279 : Forces 14 118 13 [1,6,0,4,12,9,0,8,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step117280 : Forces 14 118 13 [1,6,0,4,0,9,12,8,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117281 : Forces 14 118 13 [1,6,0,4,0,9,0,8,11,10,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70682 : Forces 14 118 12 [1,6,0,4,0,9,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step117277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117278⟩, True.intro⟩, step117279⟩, True.intro⟩, step117280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117282 : Forces 14 118 13 [1,6,0,4,0,9,0,8,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step117283 : Forces 14 118 13 [1,6,12,4,0,9,0,8,0,10,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117284 : Forces 14 118 13 [1,6,0,4,12,9,0,8,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117285 : Forces 14 118 13 [1,6,0,4,0,9,12,8,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step117286 : Forces 14 118 13 [1,6,0,4,0,9,0,8,12,10,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70683 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step117282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117283⟩, True.intro⟩, step117284⟩, True.intro⟩, step117285⟩, True.intro⟩, step117286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37553 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70679⟩, True.intro⟩, step70680⟩, True.intro⟩, step70681⟩, True.intro⟩, step70682⟩, True.intro⟩, step70683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70684 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70685 : Forces 14 118 12 [1,6,11,4,0,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70686 : Forces 14 118 12 [1,6,0,4,11,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117287 : Forces 14 118 13 [1,6,0,4,0,9,11,8,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117288 : Forces 14 118 13 [1,6,12,4,0,9,11,8,0,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step169445 : Forces 14 118 15 [1,6,0,4,12,9,11,8,0,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step169446 : Forces 14 118 15 [1,6,14,4,12,9,11,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step185848 : Forces 14 118 18 [1,6,0,4,12,9,11,8,14,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185849 : Forces 14 118 18 [1,6,17,4,12,9,11,8,14,0,10,3,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step185850 : Forces 14 118 18 [1,6,0,4,12,9,11,8,14,17,10,3,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step183776 : Forces 14 118 17 [1,6,0,4,12,9,11,8,14,0,10,3,2] [] Required := by
  refine splitGap ?_ step185848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178495 : Forces 14 118 16 [1,6,0,4,12,9,11,8,14,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183776
  decide +kernel

theorem step169447 : Forces 14 118 15 [1,6,0,4,12,9,11,8,14,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178495
  decide +kernel

theorem step169448 : Forces 14 118 15 [1,6,0,4,12,9,11,8,0,14,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x54a4a04a4e2c418820c2),(2857,p 0x4a52)] ?_
  decide +kernel

theorem step152288 : Forces 14 118 14 [1,6,0,4,12,9,11,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step169445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169447⟩, step169448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117289 : Forces 14 118 13 [1,6,0,4,12,9,11,8,0,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152288
  decide +kernel

theorem step117290 : Forces 14 118 13 [1,6,0,4,0,9,11,8,12,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step169449 : Forces 14 118 15 [1,6,0,4,0,9,11,8,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step169450 : Forces 14 118 15 [1,6,14,4,0,9,11,8,0,12,10,3,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step169451 : Forces 14 118 15 [1,6,0,4,14,9,11,8,0,12,10,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step169452 : Forces 14 118 15 [1,6,0,4,0,9,11,8,14,12,10,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step152289 : Forces 14 118 14 [1,6,0,4,0,9,11,8,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step169449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169450⟩, True.intro⟩, step169451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117291 : Forces 14 118 13 [1,6,0,4,0,9,11,8,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152289
  decide +kernel

theorem step70687 : Forces 14 118 12 [1,6,0,4,0,9,11,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117288⟩, True.intro⟩, step117289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117290⟩, step117291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117292 : Forces 14 118 13 [1,6,0,4,0,9,0,8,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117293 : Forces 14 118 13 [1,6,12,4,0,9,0,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step169453 : Forces 14 118 15 [1,6,0,4,12,9,0,8,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step169454 : Forces 14 118 15 [1,6,14,4,12,9,0,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step185851 : Forces 14 118 18 [1,6,0,4,12,9,14,8,11,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185852 : Forces 14 118 18 [1,6,17,4,12,9,14,8,11,0,10,3,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step185853 : Forces 14 118 18 [1,6,0,4,12,9,14,8,11,17,10,3,2] [] Required := by
  refine collision 4 8 8 13 43 ?_
  decide +kernel

theorem step183777 : Forces 14 118 17 [1,6,0,4,12,9,14,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step185851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178496 : Forces 14 118 16 [1,6,0,4,12,9,14,8,11,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183777
  decide +kernel

theorem step169455 : Forces 14 118 15 [1,6,0,4,12,9,14,8,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178496
  decide +kernel

theorem step169456 : Forces 14 118 15 [1,6,0,4,12,9,0,8,11,14,10,3,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step152290 : Forces 14 118 14 [1,6,0,4,12,9,0,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169455⟩, True.intro⟩, True.intro⟩, step169456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117294 : Forces 14 118 13 [1,6,0,4,12,9,0,8,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152290
  decide +kernel

theorem step169457 : Forces 14 118 15 [1,6,0,4,0,9,12,8,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169458 : Forces 14 118 15 [1,6,14,4,0,9,12,8,11,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183778 : Forces 14 118 17 [1,6,0,4,14,9,12,8,11,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183779 : Forces 14 118 17 [1,6,16,4,14,9,12,8,11,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step183780 : Forces 14 118 17 [1,6,0,4,14,9,12,8,11,16,10,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step178497 : Forces 14 118 16 [1,6,0,4,14,9,12,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step183778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169459 : Forces 14 118 15 [1,6,0,4,14,9,12,8,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178497
  decide +kernel

theorem step169460 : Forces 14 118 15 [1,6,0,4,0,9,12,8,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152291 : Forces 14 118 14 [1,6,0,4,0,9,12,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169458⟩, True.intro⟩, step169459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117295 : Forces 14 118 13 [1,6,0,4,0,9,12,8,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152291
  decide +kernel

theorem step117296 : Forces 14 118 13 [1,6,0,4,0,9,0,8,11,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70688 : Forces 14 118 12 [1,6,0,4,0,9,0,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117293⟩, True.intro⟩, step117294⟩, True.intro⟩, step117295⟩, True.intro⟩, True.intro⟩, step117296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70689 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,11,10,3,2] [] Required := by
  refine priced 10002 [(357,p 0xd9a941524e622414834518828c2),(357,p 0xb94941320e61e314824418820c2),(715,p 0xa92941120e61a314824418820c2),(1071,p 0x12948739c294a)] ?_
  decide +kernel

theorem step37554 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70685⟩, True.intro⟩, step70686⟩, True.intro⟩, step70687⟩, True.intro⟩, step70688⟩, step70689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20268 : Forces 14 118 10 [1,6,0,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37549⟩, True.intro⟩, step37550⟩, True.intro⟩, step37551⟩, True.intro⟩, step37552⟩, step37553⟩, step37554⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
