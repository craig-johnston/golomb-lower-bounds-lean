import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32813 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step32814 : Forces 14 118 11 [1,3,10,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step62310 : Forces 14 118 12 [1,3,0,8,10,0,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62311 : Forces 14 118 12 [1,3,11,8,10,0,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108097 : Forces 14 118 13 [1,3,0,8,10,11,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108098 : Forces 14 118 13 [1,3,12,8,10,11,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108099 : Forces 14 118 13 [1,3,0,8,10,11,12,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step108100 : Forces 14 118 13 [1,3,0,8,10,11,0,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step147419 : Forces 14 118 14 [1,3,0,8,10,11,0,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147420 : Forces 14 118 14 [1,3,13,8,10,11,0,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166974 : Forces 14 118 15 [1,3,0,8,10,11,13,9,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166975 : Forces 14 118 15 [1,3,14,8,10,11,13,9,6,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166976 : Forces 14 118 15 [1,3,0,8,10,11,13,9,6,14,12,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step147421 : Forces 14 118 14 [1,3,0,8,10,11,13,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step166974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147422 : Forces 14 118 14 [1,3,0,8,10,11,0,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108101 : Forces 14 118 13 [1,3,0,8,10,11,0,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147421⟩, True.intro⟩, True.intro⟩, step147422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62312 : Forces 14 118 12 [1,3,0,8,10,11,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108099⟩, True.intro⟩, True.intro⟩, step108100⟩, step108101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108102 : Forces 14 118 13 [1,3,0,8,10,0,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108103 : Forces 14 118 13 [1,3,12,8,10,0,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147423 : Forces 14 118 14 [1,3,0,8,10,12,11,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147424 : Forces 14 118 14 [1,3,13,8,10,12,11,9,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e),(2,p 0x1b6ca5245290),(2,p 0x365294)] ?_
  decide +kernel

theorem step147425 : Forces 14 118 14 [1,3,0,8,10,12,11,9,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step147426 : Forces 14 118 14 [1,3,0,8,10,12,11,9,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108104 : Forces 14 118 13 [1,3,0,8,10,12,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147425⟩, step147426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108105 : Forces 14 118 13 [1,3,0,8,10,0,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step147427 : Forces 14 118 14 [1,3,0,8,10,0,11,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147428 : Forces 14 118 14 [1,3,13,8,10,0,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166977 : Forces 14 118 15 [1,3,0,8,10,13,11,9,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166978 : Forces 14 118 15 [1,3,14,8,10,13,11,9,6,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166979 : Forces 14 118 15 [1,3,0,8,10,13,11,9,6,14,12,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step147429 : Forces 14 118 14 [1,3,0,8,10,13,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step166977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147430 : Forces 14 118 14 [1,3,0,8,10,0,11,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108106 : Forces 14 118 13 [1,3,0,8,10,0,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147428⟩, True.intro⟩, True.intro⟩, step147429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62313 : Forces 14 118 12 [1,3,0,8,10,0,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108103⟩, True.intro⟩, True.intro⟩, step108104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108105⟩, step108106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62314 : Forces 14 118 12 [1,3,0,8,10,0,0,9,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step62315 : Forces 14 118 12 [1,3,0,8,10,0,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32815 : Forces 14 118 11 [1,3,0,8,10,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62311⟩, True.intro⟩, True.intro⟩, step62312⟩, step62313⟩, True.intro⟩, True.intro⟩, step62314⟩, step62315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62316 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62317 : Forces 14 118 12 [1,3,11,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108107 : Forces 14 118 13 [1,3,0,8,11,10,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108108 : Forces 14 118 13 [1,3,12,8,11,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108109 : Forces 14 118 13 [1,3,0,8,11,10,12,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step108110 : Forces 14 118 13 [1,3,0,8,11,10,0,9,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step108111 : Forces 14 118 13 [1,3,0,8,11,10,0,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62318 : Forces 14 118 12 [1,3,0,8,11,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108109⟩, True.intro⟩, True.intro⟩, step108110⟩, step108111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108112 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108113 : Forces 14 118 13 [1,3,12,8,0,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108114 : Forces 14 118 13 [1,3,0,8,12,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step147431 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147432 : Forces 14 118 14 [1,3,13,8,0,10,11,9,6,12,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step147433 : Forces 14 118 14 [1,3,0,8,13,10,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147434 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108115 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147432⟩, True.intro⟩, step147433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147435 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147436 : Forces 14 118 14 [1,3,13,8,0,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147437 : Forces 14 118 14 [1,3,0,8,13,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147438 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108116 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147436⟩, True.intro⟩, step147437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62319 : Forces 14 118 12 [1,3,0,8,0,10,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108113⟩, True.intro⟩, step108114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108115⟩, step108116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108117 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108118 : Forces 14 118 13 [1,3,12,8,0,10,0,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108119 : Forces 14 118 13 [1,3,0,8,12,10,0,9,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147439 : Forces 14 118 14 [1,3,0,8,0,10,12,9,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147440 : Forces 14 118 14 [1,3,13,8,0,10,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147441 : Forces 14 118 14 [1,3,0,8,13,10,12,9,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147442 : Forces 14 118 14 [1,3,0,8,0,10,12,9,6,11,13,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108120 : Forces 14 118 13 [1,3,0,8,0,10,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147440⟩, True.intro⟩, step147441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108121 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62320 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108118⟩, True.intro⟩, step108119⟩, True.intro⟩, step108120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108122 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step108123 : Forces 14 118 13 [1,3,12,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147443 : Forces 14 118 14 [1,3,0,8,12,10,0,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147444 : Forces 14 118 14 [1,3,13,8,12,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147445 : Forces 14 118 14 [1,3,0,8,12,10,13,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step147446 : Forces 14 118 14 [1,3,0,8,12,10,0,9,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step108124 : Forces 14 118 13 [1,3,0,8,12,10,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147445⟩, True.intro⟩, True.intro⟩, step147446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147447 : Forces 14 118 14 [1,3,0,8,0,10,12,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147448 : Forces 14 118 14 [1,3,13,8,0,10,12,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147449 : Forces 14 118 14 [1,3,0,8,13,10,12,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147450 : Forces 14 118 14 [1,3,0,8,0,10,12,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108125 : Forces 14 118 13 [1,3,0,8,0,10,12,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147448⟩, True.intro⟩, step147449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108126 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62321 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108123⟩, True.intro⟩, step108124⟩, True.intro⟩, step108125⟩, True.intro⟩, True.intro⟩, step108126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32816 : Forces 14 118 11 [1,3,0,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62317⟩, True.intro⟩, step62318⟩, True.intro⟩, step62319⟩, True.intro⟩, True.intro⟩, step62320⟩, step62321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62322 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62323 : Forces 14 118 12 [1,3,11,8,0,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step62324 : Forces 14 118 12 [1,3,0,8,11,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step108127 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108128 : Forces 14 118 13 [1,3,12,8,0,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147451 : Forces 14 118 14 [1,3,0,8,12,11,10,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147452 : Forces 14 118 14 [1,3,13,8,12,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step147453 : Forces 14 118 14 [1,3,0,8,12,11,10,9,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step147454 : Forces 14 118 14 [1,3,0,8,12,11,10,9,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step108129 : Forces 14 118 13 [1,3,0,8,12,11,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147453⟩, step147454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147455 : Forces 14 118 14 [1,3,0,8,0,11,10,9,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147456 : Forces 14 118 14 [1,3,13,8,0,11,10,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step147457 : Forces 14 118 14 [1,3,0,8,13,11,10,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147458 : Forces 14 118 14 [1,3,0,8,0,11,10,9,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108130 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147456⟩, True.intro⟩, step147457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108131 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62325 : Forces 14 118 12 [1,3,0,8,0,11,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108128⟩, True.intro⟩, step108129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108130⟩, step108131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108132 : Forces 14 118 13 [1,3,0,8,0,0,10,9,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step108133 : Forces 14 118 13 [1,3,12,8,0,0,10,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108134 : Forces 14 118 13 [1,3,0,8,12,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step147459 : Forces 14 118 14 [1,3,0,8,0,12,10,9,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147460 : Forces 14 118 14 [1,3,13,8,0,12,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147461 : Forces 14 118 14 [1,3,0,8,13,12,10,9,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147462 : Forces 14 118 14 [1,3,0,8,0,12,10,9,6,11,13,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108135 : Forces 14 118 13 [1,3,0,8,0,12,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147460⟩, True.intro⟩, step147461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108136 : Forces 14 118 13 [1,3,0,8,0,0,10,9,6,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62326 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108133⟩, True.intro⟩, step108134⟩, step108135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108137 : Forces 14 118 13 [1,3,0,8,0,0,10,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step108138 : Forces 14 118 13 [1,3,12,8,0,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147463 : Forces 14 118 14 [1,3,0,8,12,0,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147464 : Forces 14 118 14 [1,3,13,8,12,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147465 : Forces 14 118 14 [1,3,0,8,12,13,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147466 : Forces 14 118 14 [1,3,0,8,12,0,10,9,6,13,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108139 : Forces 14 118 13 [1,3,0,8,12,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147464⟩, True.intro⟩, True.intro⟩, step147465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147467 : Forces 14 118 14 [1,3,0,8,0,12,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147468 : Forces 14 118 14 [1,3,13,8,0,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147469 : Forces 14 118 14 [1,3,0,8,13,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147470 : Forces 14 118 14 [1,3,0,8,0,12,10,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108140 : Forces 14 118 13 [1,3,0,8,0,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147468⟩, True.intro⟩, step147469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108141 : Forces 14 118 13 [1,3,0,8,0,0,10,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62327 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108138⟩, True.intro⟩, step108139⟩, step108140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32817 : Forces 14 118 11 [1,3,0,8,0,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62323⟩, True.intro⟩, step62324⟩, step62325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62326⟩, step62327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62328 : Forces 14 118 12 [1,3,0,8,0,0,0,9,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step62329 : Forces 14 118 12 [1,3,11,8,0,0,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step62330 : Forces 14 118 12 [1,3,0,8,11,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step108142 : Forces 14 118 13 [1,3,0,8,0,11,0,9,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108143 : Forces 14 118 13 [1,3,12,8,0,11,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108144 : Forces 14 118 13 [1,3,0,8,12,11,0,9,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147471 : Forces 14 118 14 [1,3,0,8,0,11,12,9,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147472 : Forces 14 118 14 [1,3,13,8,0,11,12,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147473 : Forces 14 118 14 [1,3,0,8,13,11,12,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147474 : Forces 14 118 14 [1,3,0,8,0,11,12,9,6,10,13,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step108145 : Forces 14 118 13 [1,3,0,8,0,11,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147472⟩, True.intro⟩, step147473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108146 : Forces 14 118 13 [1,3,0,8,0,11,0,9,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62331 : Forces 14 118 12 [1,3,0,8,0,11,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108143⟩, True.intro⟩, step108144⟩, True.intro⟩, step108145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108147 : Forces 14 118 13 [1,3,0,8,0,0,11,9,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step108148 : Forces 14 118 13 [1,3,12,8,0,0,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108149 : Forces 14 118 13 [1,3,0,8,12,0,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step147475 : Forces 14 118 14 [1,3,0,8,0,12,11,9,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147476 : Forces 14 118 14 [1,3,13,8,0,12,11,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147477 : Forces 14 118 14 [1,3,0,8,13,12,11,9,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step147478 : Forces 14 118 14 [1,3,0,8,0,12,11,9,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108150 : Forces 14 118 13 [1,3,0,8,0,12,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147476⟩, True.intro⟩, step147477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108151 : Forces 14 118 13 [1,3,0,8,0,0,11,9,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step62332 : Forces 14 118 12 [1,3,0,8,0,0,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108148⟩, True.intro⟩, step108149⟩, step108150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62333 : Forces 14 118 12 [1,3,0,8,0,0,0,9,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32818 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62329⟩, True.intro⟩, step62330⟩, step62331⟩, step62332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32819 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17541 : Forces 14 118 10 [1,3,0,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32814⟩, True.intro⟩, step32815⟩, step32816⟩, step32817⟩, True.intro⟩, True.intro⟩, step32818⟩, step32819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32820 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa9a2394834518828c2),(2,p 0x6cd5a8aa689e314824418820c2),(2,p 0x356b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step32821 : Forces 14 118 11 [1,3,10,8,0,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x6cd5a86ad25d54d11ca40c51852882942),(513,p 0x6cd5a86ad25554cf18a40a51852882942),(256,p 0x2d6b2689a294a)] ?_
  decide +kernel

theorem step32822 : Forces 14 118 11 [1,3,0,8,10,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step62334 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step62335 : Forces 14 118 12 [1,3,11,8,0,10,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62336 : Forces 14 118 12 [1,3,0,8,11,10,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step62337 : Forces 14 118 12 [1,3,0,8,0,10,11,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step108152 : Forces 14 118 13 [1,3,0,8,0,10,0,11,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108153 : Forces 14 118 13 [1,3,12,8,0,10,0,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108154 : Forces 14 118 13 [1,3,0,8,12,10,0,11,6,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147479 : Forces 14 118 14 [1,3,0,8,0,10,12,11,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147480 : Forces 14 118 14 [1,3,13,8,0,10,12,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147481 : Forces 14 118 14 [1,3,0,8,13,10,12,11,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step147482 : Forces 14 118 14 [1,3,0,8,0,10,12,11,6,9,13,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108155 : Forces 14 118 13 [1,3,0,8,0,10,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147480⟩, True.intro⟩, step147481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108156 : Forces 14 118 13 [1,3,0,8,0,10,0,11,6,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62338 : Forces 14 118 12 [1,3,0,8,0,10,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108153⟩, True.intro⟩, step108154⟩, True.intro⟩, step108155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62339 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step32823 : Forces 14 118 11 [1,3,0,8,0,10,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62335⟩, True.intro⟩, step62336⟩, True.intro⟩, step62337⟩, step62338⟩, True.intro⟩, True.intro⟩, step62339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32824 : Forces 14 118 11 [1,3,0,8,0,0,10,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step32825 : Forces 14 118 11 [1,3,0,8,0,0,0,10,6,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682aaa2394834518828c2),(527,p 0x366ad435692a99e31482c518828c2)] ?_
  decide +kernel

theorem step32826 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,9,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17542 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step32820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32821⟩, True.intro⟩, step32822⟩, step32823⟩, step32824⟩, step32825⟩, True.intro⟩, True.intro⟩, step32826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32827 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step32828 : Forces 14 118 11 [1,3,10,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step62340 : Forces 14 118 12 [1,3,0,8,10,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step62341 : Forces 14 118 12 [1,3,11,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108157 : Forces 14 118 13 [1,3,0,8,10,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108158 : Forces 14 118 13 [1,3,12,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147483 : Forces 14 118 14 [1,3,0,8,10,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147484 : Forces 14 118 14 [1,3,13,8,10,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176935 : Forces 14 118 16 [1,3,0,8,10,11,12,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176936 : Forces 14 118 16 [1,3,15,8,10,11,12,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step176937 : Forces 14 118 16 [1,3,0,8,10,11,12,13,6,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step166980 : Forces 14 118 15 [1,3,0,8,10,11,12,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147485 : Forces 14 118 14 [1,3,0,8,10,11,12,13,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166980
  decide +kernel

theorem step147486 : Forces 14 118 14 [1,3,0,8,10,11,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108159 : Forces 14 118 13 [1,3,0,8,10,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147485⟩, True.intro⟩, step147486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108160 : Forces 14 118 13 [1,3,0,8,10,11,0,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108161 : Forces 14 118 13 [1,3,0,8,10,11,0,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62342 : Forces 14 118 12 [1,3,0,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108159⟩, step108160⟩, True.intro⟩, step108161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108162 : Forces 14 118 13 [1,3,0,8,10,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108163 : Forces 14 118 13 [1,3,12,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147487 : Forces 14 118 14 [1,3,0,8,10,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147488 : Forces 14 118 14 [1,3,13,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147489 : Forces 14 118 14 [1,3,0,8,10,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147490 : Forces 14 118 14 [1,3,0,8,10,12,11,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step108164 : Forces 14 118 13 [1,3,0,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147489⟩, True.intro⟩, step147490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108165 : Forces 14 118 13 [1,3,0,8,10,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108166 : Forces 14 118 13 [1,3,0,8,10,0,11,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step62343 : Forces 14 118 12 [1,3,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108163⟩, True.intro⟩, True.intro⟩, step108164⟩, True.intro⟩, step108165⟩, True.intro⟩, step108166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108167 : Forces 14 118 13 [1,3,0,8,10,0,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step108168 : Forces 14 118 13 [1,3,12,8,10,0,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147491 : Forces 14 118 14 [1,3,0,8,10,12,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147492 : Forces 14 118 14 [1,3,13,8,10,12,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147493 : Forces 14 118 14 [1,3,0,8,10,12,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147494 : Forces 14 118 14 [1,3,0,8,10,12,0,11,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step108169 : Forces 14 118 13 [1,3,0,8,10,12,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147493⟩, True.intro⟩, True.intro⟩, step147494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147495 : Forces 14 118 14 [1,3,0,8,10,0,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147496 : Forces 14 118 14 [1,3,13,8,10,0,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147497 : Forces 14 118 14 [1,3,0,8,10,13,12,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step147498 : Forces 14 118 14 [1,3,0,8,10,0,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108170 : Forces 14 118 13 [1,3,0,8,10,0,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147496⟩, True.intro⟩, True.intro⟩, step147497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108171 : Forces 14 118 13 [1,3,0,8,10,0,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step62344 : Forces 14 118 12 [1,3,0,8,10,0,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108168⟩, True.intro⟩, True.intro⟩, step108169⟩, step108170⟩, True.intro⟩, True.intro⟩, step108171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62345 : Forces 14 118 12 [1,3,0,8,10,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step32829 : Forces 14 118 11 [1,3,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62341⟩, True.intro⟩, True.intro⟩, step62342⟩, step62343⟩, step62344⟩, True.intro⟩, step62345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62346 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step62347 : Forces 14 118 12 [1,3,11,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108172 : Forces 14 118 13 [1,3,0,8,11,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108173 : Forces 14 118 13 [1,3,12,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147499 : Forces 14 118 14 [1,3,0,8,11,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147500 : Forces 14 118 14 [1,3,13,8,11,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147501 : Forces 14 118 14 [1,3,0,8,11,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147502 : Forces 14 118 14 [1,3,0,8,11,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108174 : Forces 14 118 13 [1,3,0,8,11,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147501⟩, True.intro⟩, step147502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147503 : Forces 14 118 14 [1,3,0,8,11,10,0,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147504 : Forces 14 118 14 [1,3,13,8,11,10,0,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176938 : Forces 14 118 16 [1,3,0,8,11,10,13,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176939 : Forces 14 118 16 [1,3,15,8,11,10,13,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176940 : Forces 14 118 16 [1,3,0,8,11,10,13,12,6,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step166981 : Forces 14 118 15 [1,3,0,8,11,10,13,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147505 : Forces 14 118 14 [1,3,0,8,11,10,13,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166981
  decide +kernel

theorem step147506 : Forces 14 118 14 [1,3,0,8,11,10,0,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108175 : Forces 14 118 13 [1,3,0,8,11,10,0,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147505⟩, True.intro⟩, True.intro⟩, step147506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108176 : Forces 14 118 13 [1,3,0,8,11,10,0,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62348 : Forces 14 118 12 [1,3,0,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108174⟩, step108175⟩, True.intro⟩, step108176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108177 : Forces 14 118 13 [1,3,0,8,0,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108178 : Forces 14 118 13 [1,3,12,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147507 : Forces 14 118 14 [1,3,0,8,12,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147508 : Forces 14 118 14 [1,3,13,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147509 : Forces 14 118 14 [1,3,0,8,12,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147510 : Forces 14 118 14 [1,3,0,8,12,10,11,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step108179 : Forces 14 118 13 [1,3,0,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147509⟩, True.intro⟩, step147510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147511 : Forces 14 118 14 [1,3,0,8,0,10,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147512 : Forces 14 118 14 [1,3,13,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147513 : Forces 14 118 14 [1,3,0,8,13,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step147514 : Forces 14 118 14 [1,3,0,8,0,10,11,12,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108180 : Forces 14 118 13 [1,3,0,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147512⟩, True.intro⟩, step147513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108181 : Forces 14 118 13 [1,3,0,8,0,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step62349 : Forces 14 118 12 [1,3,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108178⟩, True.intro⟩, step108179⟩, True.intro⟩, True.intro⟩, step108180⟩, True.intro⟩, step108181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108182 : Forces 14 118 13 [1,3,0,8,0,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step108183 : Forces 14 118 13 [1,3,12,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147515 : Forces 14 118 14 [1,3,0,8,12,10,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147516 : Forces 14 118 14 [1,3,13,8,12,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147517 : Forces 14 118 14 [1,3,0,8,12,10,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147518 : Forces 14 118 14 [1,3,0,8,12,10,0,11,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step108184 : Forces 14 118 13 [1,3,0,8,12,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147517⟩, True.intro⟩, True.intro⟩, step147518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147519 : Forces 14 118 14 [1,3,0,8,0,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147520 : Forces 14 118 14 [1,3,13,8,0,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147521 : Forces 14 118 14 [1,3,0,8,13,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step147522 : Forces 14 118 14 [1,3,0,8,0,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108185 : Forces 14 118 13 [1,3,0,8,0,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147520⟩, True.intro⟩, step147521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108186 : Forces 14 118 13 [1,3,0,8,0,10,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62350 : Forces 14 118 12 [1,3,0,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108183⟩, True.intro⟩, step108184⟩, True.intro⟩, step108185⟩, True.intro⟩, True.intro⟩, step108186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62351 : Forces 14 118 12 [1,3,0,8,0,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step32830 : Forces 14 118 11 [1,3,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62347⟩, True.intro⟩, step62348⟩, True.intro⟩, step62349⟩, step62350⟩, True.intro⟩, step62351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62352 : Forces 14 118 12 [1,3,0,8,0,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62353 : Forces 14 118 12 [1,3,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108187 : Forces 14 118 13 [1,3,0,8,11,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108188 : Forces 14 118 13 [1,3,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147523 : Forces 14 118 14 [1,3,0,8,11,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147524 : Forces 14 118 14 [1,3,13,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147525 : Forces 14 118 14 [1,3,0,8,11,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147526 : Forces 14 118 14 [1,3,0,8,11,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step108189 : Forces 14 118 13 [1,3,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147525⟩, True.intro⟩, step147526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147527 : Forces 14 118 14 [1,3,0,8,11,0,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147528 : Forces 14 118 14 [1,3,13,8,11,0,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176941 : Forces 14 118 16 [1,3,0,8,11,13,10,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176942 : Forces 14 118 16 [1,3,15,8,11,13,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176943 : Forces 14 118 16 [1,3,0,8,11,13,10,12,6,15,9,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step166982 : Forces 14 118 15 [1,3,0,8,11,13,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147529 : Forces 14 118 14 [1,3,0,8,11,13,10,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166982
  decide +kernel

theorem step147530 : Forces 14 118 14 [1,3,0,8,11,0,10,12,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step108190 : Forces 14 118 13 [1,3,0,8,11,0,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147528⟩, True.intro⟩, True.intro⟩, step147529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108191 : Forces 14 118 13 [1,3,0,8,11,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62354 : Forces 14 118 12 [1,3,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108188⟩, True.intro⟩, True.intro⟩, step108189⟩, True.intro⟩, step108190⟩, True.intro⟩, step108191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108192 : Forces 14 118 13 [1,3,0,8,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108193 : Forces 14 118 13 [1,3,12,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147531 : Forces 14 118 14 [1,3,0,8,12,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147532 : Forces 14 118 14 [1,3,13,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147533 : Forces 14 118 14 [1,3,0,8,12,11,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step147534 : Forces 14 118 14 [1,3,0,8,12,11,10,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step108194 : Forces 14 118 13 [1,3,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147533⟩, True.intro⟩, step147534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147535 : Forces 14 118 14 [1,3,0,8,0,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147536 : Forces 14 118 14 [1,3,13,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147537 : Forces 14 118 14 [1,3,0,8,13,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147538 : Forces 14 118 14 [1,3,0,8,0,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step108195 : Forces 14 118 13 [1,3,0,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147536⟩, True.intro⟩, step147537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108196 : Forces 14 118 13 [1,3,0,8,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step62355 : Forces 14 118 12 [1,3,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108193⟩, True.intro⟩, step108194⟩, True.intro⟩, True.intro⟩, step108195⟩, True.intro⟩, step108196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108197 : Forces 14 118 13 [1,3,0,8,0,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step108198 : Forces 14 118 13 [1,3,12,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147539 : Forces 14 118 14 [1,3,0,8,12,0,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147540 : Forces 14 118 14 [1,3,13,8,12,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176944 : Forces 14 118 16 [1,3,0,8,12,13,10,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176945 : Forces 14 118 16 [1,3,15,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step176946 : Forces 14 118 16 [1,3,0,8,12,13,10,11,6,15,9,5,2] [] Required := by
  refine collision 4 7 8 12 35 ?_
  decide +kernel

theorem step166983 : Forces 14 118 15 [1,3,0,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step176944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147541 : Forces 14 118 14 [1,3,0,8,12,13,10,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166983
  decide +kernel

theorem step147542 : Forces 14 118 14 [1,3,0,8,12,0,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step108199 : Forces 14 118 13 [1,3,0,8,12,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147540⟩, True.intro⟩, True.intro⟩, step147541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147543 : Forces 14 118 14 [1,3,0,8,0,12,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147544 : Forces 14 118 14 [1,3,13,8,0,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147545 : Forces 14 118 14 [1,3,0,8,13,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147546 : Forces 14 118 14 [1,3,0,8,0,12,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step108200 : Forces 14 118 13 [1,3,0,8,0,12,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147544⟩, True.intro⟩, step147545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108201 : Forces 14 118 13 [1,3,0,8,0,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step62356 : Forces 14 118 12 [1,3,0,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108198⟩, True.intro⟩, step108199⟩, step108200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62357 : Forces 14 118 12 [1,3,0,8,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 10002 [(31,p 0x5ca41caa2394834518828c2),(550,p 0x5ca41c9a2394834518828c2),(31,p 0x54a41c9a231482c418820c2),(137,p 0x54941c89e31482c418820c2),(352,p 0x54941c89e314824418820c2),(107,p 0x54841c89e294824318818c2),(31,p 0x21081e294a1c318818c2),(351,p 0x421034529418c6),(31,p 0x10840631818c6)] ?_
  decide +kernel

theorem step32831 : Forces 14 118 11 [1,3,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62353⟩, True.intro⟩, step62354⟩, step62355⟩, True.intro⟩, step62356⟩, True.intro⟩, step62357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32832 : Forces 14 118 11 [1,3,0,8,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step32833 : Forces 14 118 11 [1,3,0,8,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17543 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step32827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32828⟩, True.intro⟩, step32829⟩, step32830⟩, step32831⟩, step32832⟩, True.intro⟩, step32833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17544 : Forces 14 118 10 [1,3,0,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
