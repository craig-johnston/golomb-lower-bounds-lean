import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37555 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37556 : Forces 14 118 11 [1,6,10,4,0,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step70690 : Forces 14 118 12 [1,6,0,4,10,0,9,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70691 : Forces 14 118 12 [1,6,11,4,10,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step70692 : Forces 14 118 12 [1,6,0,4,10,11,9,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step117297 : Forces 14 118 13 [1,6,0,4,10,0,9,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117298 : Forces 14 118 13 [1,6,12,4,10,0,9,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117299 : Forces 14 118 13 [1,6,0,4,10,12,9,8,11,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48b520528e34518828c2),(1,p 0x1b6cb524529034518828c2)] ?_
  decide +kernel

theorem step117300 : Forces 14 118 13 [1,6,0,4,10,0,9,8,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117301 : Forces 14 118 13 [1,6,0,4,10,0,9,8,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70693 : Forces 14 118 12 [1,6,0,4,10,0,9,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117298⟩, True.intro⟩, True.intro⟩, step117299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117300⟩, step117301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70694 : Forces 14 118 12 [1,6,0,4,10,0,9,8,0,11,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad454a4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step70695 : Forces 14 118 12 [1,6,0,4,10,0,9,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37557 : Forces 14 118 11 [1,6,0,4,10,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70691⟩, True.intro⟩, True.intro⟩, step70692⟩, True.intro⟩, True.intro⟩, step70693⟩, step70694⟩, step70695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70696 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70697 : Forces 14 118 12 [1,6,11,4,0,10,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step70698 : Forces 14 118 12 [1,6,0,4,11,10,9,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step70699 : Forces 14 118 12 [1,6,0,4,0,10,9,8,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step117302 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117303 : Forces 14 118 13 [1,6,12,4,0,10,9,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117304 : Forces 14 118 13 [1,6,0,4,12,10,9,8,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152292 : Forces 14 118 14 [1,6,0,4,0,10,9,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152293 : Forces 14 118 14 [1,6,13,4,0,10,9,8,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152294 : Forces 14 118 14 [1,6,0,4,13,10,9,8,12,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step152295 : Forces 14 118 14 [1,6,0,4,0,10,9,8,12,11,13,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117305 : Forces 14 118 13 [1,6,0,4,0,10,9,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152293⟩, True.intro⟩, step152294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117306 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70700 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117303⟩, True.intro⟩, step117304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117305⟩, True.intro⟩, step117306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117307 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117308 : Forces 14 118 13 [1,6,12,4,0,10,9,8,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117309 : Forces 14 118 13 [1,6,0,4,12,10,9,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152296 : Forces 14 118 14 [1,6,0,4,0,10,9,8,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152297 : Forces 14 118 14 [1,6,13,4,0,10,9,8,12,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step152298 : Forces 14 118 14 [1,6,0,4,13,10,9,8,12,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152299 : Forces 14 118 14 [1,6,0,4,0,10,9,8,12,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117310 : Forces 14 118 13 [1,6,0,4,0,10,9,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152297⟩, True.intro⟩, step152298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152300 : Forces 14 118 14 [1,6,0,4,0,10,9,8,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152301 : Forces 14 118 14 [1,6,13,4,0,10,9,8,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 11 23 ?_
  decide +kernel

theorem step152302 : Forces 14 118 14 [1,6,0,4,13,10,9,8,0,12,11,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step152303 : Forces 14 118 14 [1,6,0,4,0,10,9,8,13,12,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117311 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step152300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152301⟩, True.intro⟩, step152302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70701 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117308⟩, True.intro⟩, step117309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117310⟩, step117311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37558 : Forces 14 118 11 [1,6,0,4,0,10,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70697⟩, True.intro⟩, step70698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70699⟩, step70700⟩, step70701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70702 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70703 : Forces 14 118 12 [1,6,11,4,0,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step117312 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117313 : Forces 14 118 13 [1,6,12,4,11,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117314 : Forces 14 118 13 [1,6,0,4,11,12,9,8,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117315 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117316 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70704 : Forces 14 118 12 [1,6,0,4,11,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117313⟩, True.intro⟩, True.intro⟩, step117314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117315⟩, step117316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117317 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117318 : Forces 14 118 13 [1,6,12,4,0,11,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117319 : Forces 14 118 13 [1,6,0,4,12,11,9,8,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152304 : Forces 14 118 14 [1,6,0,4,0,11,9,8,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152305 : Forces 14 118 14 [1,6,13,4,0,11,9,8,10,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step152306 : Forces 14 118 14 [1,6,0,4,13,11,9,8,10,12,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152307 : Forces 14 118 14 [1,6,0,4,0,11,9,8,10,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step117320 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152305⟩, True.intro⟩, step152306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117321 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70705 : Forces 14 118 12 [1,6,0,4,0,11,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117318⟩, True.intro⟩, step117319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117320⟩, step117321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117322 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117323 : Forces 14 118 13 [1,6,12,4,0,0,9,8,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117324 : Forces 14 118 13 [1,6,0,4,12,0,9,8,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117325 : Forces 14 118 13 [1,6,0,4,0,12,9,8,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117326 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70706 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step117322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117323⟩, True.intro⟩, step117324⟩, step117325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117327 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117328 : Forces 14 118 13 [1,6,12,4,0,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117329 : Forces 14 118 13 [1,6,0,4,12,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152308 : Forces 14 118 14 [1,6,0,4,0,12,9,8,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152309 : Forces 14 118 14 [1,6,13,4,0,12,9,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step152310 : Forces 14 118 14 [1,6,0,4,13,12,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152311 : Forces 14 118 14 [1,6,0,4,0,12,9,8,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117330 : Forces 14 118 13 [1,6,0,4,0,12,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152309⟩, True.intro⟩, step152310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117331 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,12,11,3,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step70707 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117328⟩, True.intro⟩, step117329⟩, step117330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37559 : Forces 14 118 11 [1,6,0,4,0,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70703⟩, True.intro⟩, step70704⟩, step70705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70706⟩, step70707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70708 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70709 : Forces 14 118 12 [1,6,11,4,0,0,9,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step117332 : Forces 14 118 13 [1,6,0,4,11,0,9,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step117333 : Forces 14 118 13 [1,6,12,4,11,0,9,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step117334 : Forces 14 118 13 [1,6,0,4,11,12,9,8,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step117335 : Forces 14 118 13 [1,6,0,4,11,0,9,8,12,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117336 : Forces 14 118 13 [1,6,0,4,11,0,9,8,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70710 : Forces 14 118 12 [1,6,0,4,11,0,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step117332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117333⟩, True.intro⟩, True.intro⟩, step117334⟩, True.intro⟩, True.intro⟩, step117335⟩, True.intro⟩, step117336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117337 : Forces 14 118 13 [1,6,0,4,0,11,9,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117338 : Forces 14 118 13 [1,6,12,4,0,11,9,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x1b356a2a525029271293111ca40c51852882942),(1389,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step117339 : Forces 14 118 13 [1,6,0,4,12,11,9,8,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step117340 : Forces 14 118 13 [1,6,0,4,0,11,9,8,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117341 : Forces 14 118 13 [1,6,0,4,0,11,9,8,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70711 : Forces 14 118 12 [1,6,0,4,0,11,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step117337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117338⟩, True.intro⟩, step117339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117340⟩, True.intro⟩, step117341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117342 : Forces 14 118 13 [1,6,0,4,0,0,9,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117343 : Forces 14 118 13 [1,6,12,4,0,0,9,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117344 : Forces 14 118 13 [1,6,0,4,12,0,9,8,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117345 : Forces 14 118 13 [1,6,0,4,0,12,9,8,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117346 : Forces 14 118 13 [1,6,0,4,0,0,9,8,11,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70712 : Forces 14 118 12 [1,6,0,4,0,0,9,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step117342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117343⟩, True.intro⟩, step117344⟩, step117345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117347 : Forces 14 118 13 [1,6,0,4,0,0,9,8,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step117348 : Forces 14 118 13 [1,6,12,4,0,0,9,8,0,10,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117349 : Forces 14 118 13 [1,6,0,4,12,0,9,8,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117350 : Forces 14 118 13 [1,6,0,4,0,12,9,8,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step117351 : Forces 14 118 13 [1,6,0,4,0,0,9,8,12,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70713 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step117347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117348⟩, True.intro⟩, step117349⟩, step117350⟩, True.intro⟩, True.intro⟩, step117351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37560 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70709⟩, True.intro⟩, step70710⟩, step70711⟩, True.intro⟩, True.intro⟩, step70712⟩, True.intro⟩, step70713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70714 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70715 : Forces 14 118 12 [1,6,11,4,0,0,9,8,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70716 : Forces 14 118 12 [1,6,0,4,11,0,9,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117352 : Forces 14 118 13 [1,6,0,4,0,11,9,8,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117353 : Forces 14 118 13 [1,6,12,4,0,11,9,8,0,0,10,3,2] [] Required := by
  refine priced 10001 [(833,p 0xdae525025271e3148),(834,p 0xdaa4a5025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step117354 : Forces 14 118 13 [1,6,0,4,12,11,9,8,0,0,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5494a04a4e2c418820c2),(2857,p 0x2a4a52)] ?_
  decide +kernel

theorem step117355 : Forces 14 118 13 [1,6,0,4,0,11,9,8,12,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step169461 : Forces 14 118 15 [1,6,0,4,0,11,9,8,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step169462 : Forces 14 118 15 [1,6,14,4,0,11,9,8,0,12,10,3,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step169463 : Forces 14 118 15 [1,6,0,4,14,11,9,8,0,12,10,3,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step169464 : Forces 14 118 15 [1,6,0,4,0,11,9,8,14,12,10,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step152312 : Forces 14 118 14 [1,6,0,4,0,11,9,8,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step169461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169462⟩, True.intro⟩, step169463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117356 : Forces 14 118 13 [1,6,0,4,0,11,9,8,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152312
  decide +kernel

theorem step70717 : Forces 14 118 12 [1,6,0,4,0,11,9,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117353⟩, True.intro⟩, step117354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117355⟩, step117356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117357 : Forces 14 118 13 [1,6,0,4,0,0,9,8,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117358 : Forces 14 118 13 [1,6,12,4,0,0,9,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117359 : Forces 14 118 13 [1,6,0,4,12,0,9,8,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step169465 : Forces 14 118 15 [1,6,0,4,0,12,9,8,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169466 : Forces 14 118 15 [1,6,14,4,0,12,9,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step183781 : Forces 14 118 17 [1,6,0,4,14,12,9,8,11,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183782 : Forces 14 118 17 [1,6,16,4,14,12,9,8,11,0,10,3,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step183783 : Forces 14 118 17 [1,6,0,4,14,12,9,8,11,16,10,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step178498 : Forces 14 118 16 [1,6,0,4,14,12,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step183781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169467 : Forces 14 118 15 [1,6,0,4,14,12,9,8,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178498
  decide +kernel

theorem step169468 : Forces 14 118 15 [1,6,0,4,0,12,9,8,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152313 : Forces 14 118 14 [1,6,0,4,0,12,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169466⟩, True.intro⟩, step169467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117360 : Forces 14 118 13 [1,6,0,4,0,12,9,8,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152313
  decide +kernel

theorem step117361 : Forces 14 118 13 [1,6,0,4,0,0,9,8,11,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step70718 : Forces 14 118 12 [1,6,0,4,0,0,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117358⟩, True.intro⟩, step117359⟩, step117360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117362 : Forces 14 118 13 [1,6,0,4,0,0,9,8,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step117363 : Forces 14 118 13 [1,6,12,4,0,0,9,8,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step117364 : Forces 14 118 13 [1,6,0,4,12,0,9,8,0,11,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x5ca4a04a4e44731431882c418820c2),(1428,p 0x94a4318c)] ?_
  decide +kernel

theorem step117365 : Forces 14 118 13 [1,6,0,4,0,12,9,8,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step117366 : Forces 14 118 13 [1,6,0,4,0,0,9,8,12,11,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step70719 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step117362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117363⟩, True.intro⟩, step117364⟩, step117365⟩, True.intro⟩, True.intro⟩, step117366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37561 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70715⟩, True.intro⟩, step70716⟩, step70717⟩, True.intro⟩, True.intro⟩, step70718⟩, step70719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20269 : Forces 14 118 10 [1,6,0,4,0,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37556⟩, True.intro⟩, step37557⟩, step37558⟩, True.intro⟩, True.intro⟩, step37559⟩, step37560⟩, step37561⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
