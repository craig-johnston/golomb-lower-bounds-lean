import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32540 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step32541 : Forces 14 118 11 [1,3,10,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step61332 : Forces 14 118 12 [1,3,0,8,10,0,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61333 : Forces 14 118 12 [1,3,11,8,10,0,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106026 : Forces 14 118 13 [1,3,0,8,10,11,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106027 : Forces 14 118 13 [1,3,12,8,10,11,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106028 : Forces 14 118 13 [1,3,0,8,10,11,12,6,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106029 : Forces 14 118 13 [1,3,0,8,10,11,0,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145663 : Forces 14 118 14 [1,3,0,8,10,11,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145664 : Forces 14 118 14 [1,3,13,8,10,11,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145665 : Forces 14 118 14 [1,3,0,8,10,11,13,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step145666 : Forces 14 118 14 [1,3,0,8,10,11,0,6,9,13,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step106030 : Forces 14 118 13 [1,3,0,8,10,11,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step145663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145665⟩, True.intro⟩, True.intro⟩, step145666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61334 : Forces 14 118 12 [1,3,0,8,10,11,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106028⟩, True.intro⟩, True.intro⟩, step106029⟩, step106030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106031 : Forces 14 118 13 [1,3,0,8,10,0,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106032 : Forces 14 118 13 [1,3,12,8,10,0,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145667 : Forces 14 118 14 [1,3,0,8,10,12,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145668 : Forces 14 118 14 [1,3,13,8,10,12,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145669 : Forces 14 118 14 [1,3,0,8,10,12,11,6,9,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145670 : Forces 14 118 14 [1,3,0,8,10,12,11,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step106033 : Forces 14 118 13 [1,3,0,8,10,12,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145669⟩, step145670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145671 : Forces 14 118 14 [1,3,0,8,10,0,11,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145672 : Forces 14 118 14 [1,3,13,8,10,0,11,6,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step145673 : Forces 14 118 14 [1,3,0,8,10,13,11,6,9,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145674 : Forces 14 118 14 [1,3,0,8,10,0,11,6,9,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step106034 : Forces 14 118 13 [1,3,0,8,10,0,11,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step145671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145672⟩, True.intro⟩, True.intro⟩, step145673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106035 : Forces 14 118 13 [1,3,0,8,10,0,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61335 : Forces 14 118 12 [1,3,0,8,10,0,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106032⟩, True.intro⟩, True.intro⟩, step106033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106034⟩, step106035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106036 : Forces 14 118 13 [1,3,0,8,10,0,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step106037 : Forces 14 118 13 [1,3,12,8,10,0,0,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106038 : Forces 14 118 13 [1,3,0,8,10,12,0,6,9,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106039 : Forces 14 118 13 [1,3,0,8,10,0,12,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106040 : Forces 14 118 13 [1,3,0,8,10,0,0,6,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61336 : Forces 14 118 12 [1,3,0,8,10,0,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106037⟩, True.intro⟩, True.intro⟩, step106038⟩, step106039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61337 : Forces 14 118 12 [1,3,0,8,10,0,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32542 : Forces 14 118 11 [1,3,0,8,10,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61333⟩, True.intro⟩, True.intro⟩, step61334⟩, step61335⟩, True.intro⟩, True.intro⟩, step61336⟩, step61337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61338 : Forces 14 118 12 [1,3,0,8,0,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61339 : Forces 14 118 12 [1,3,11,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106041 : Forces 14 118 13 [1,3,0,8,11,10,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106042 : Forces 14 118 13 [1,3,12,8,11,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145675 : Forces 14 118 14 [1,3,0,8,11,10,12,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145676 : Forces 14 118 14 [1,3,13,8,11,10,12,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step145677 : Forces 14 118 14 [1,3,0,8,11,10,12,6,9,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145678 : Forces 14 118 14 [1,3,0,8,11,10,12,6,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106043 : Forces 14 118 13 [1,3,0,8,11,10,12,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145677⟩, step145678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106044 : Forces 14 118 13 [1,3,0,8,11,10,0,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step106045 : Forces 14 118 13 [1,3,0,8,11,10,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61340 : Forces 14 118 12 [1,3,0,8,11,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106043⟩, True.intro⟩, True.intro⟩, step106044⟩, step106045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106046 : Forces 14 118 13 [1,3,0,8,0,10,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106047 : Forces 14 118 13 [1,3,12,8,0,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145679 : Forces 14 118 14 [1,3,0,8,12,10,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145680 : Forces 14 118 14 [1,3,13,8,12,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145681 : Forces 14 118 14 [1,3,0,8,12,10,11,6,9,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145682 : Forces 14 118 14 [1,3,0,8,12,10,11,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106048 : Forces 14 118 13 [1,3,0,8,12,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145681⟩, step145682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106049 : Forces 14 118 13 [1,3,0,8,0,10,11,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106050 : Forces 14 118 13 [1,3,0,8,0,10,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61341 : Forces 14 118 12 [1,3,0,8,0,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106047⟩, True.intro⟩, step106048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106049⟩, step106050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106051 : Forces 14 118 13 [1,3,0,8,0,10,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106052 : Forces 14 118 13 [1,3,12,8,0,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106053 : Forces 14 118 13 [1,3,0,8,12,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145683 : Forces 14 118 14 [1,3,0,8,0,10,12,6,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145684 : Forces 14 118 14 [1,3,13,8,0,10,12,6,9,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step145685 : Forces 14 118 14 [1,3,0,8,13,10,12,6,9,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145686 : Forces 14 118 14 [1,3,0,8,0,10,12,6,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106054 : Forces 14 118 13 [1,3,0,8,0,10,12,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step145683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145684⟩, True.intro⟩, step145685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106055 : Forces 14 118 13 [1,3,0,8,0,10,0,6,9,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61342 : Forces 14 118 12 [1,3,0,8,0,10,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106052⟩, True.intro⟩, step106053⟩, True.intro⟩, step106054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106056 : Forces 14 118 13 [1,3,0,8,0,10,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step106057 : Forces 14 118 13 [1,3,12,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145687 : Forces 14 118 14 [1,3,0,8,12,10,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145688 : Forces 14 118 14 [1,3,13,8,12,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step166582 : Forces 14 118 15 [1,3,0,8,12,10,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166583 : Forces 14 118 15 [1,3,14,8,12,10,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step166584 : Forces 14 118 15 [1,3,0,8,12,10,13,6,9,14,11,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step145689 : Forces 14 118 14 [1,3,0,8,12,10,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step166582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145690 : Forces 14 118 14 [1,3,0,8,12,10,0,6,9,13,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step106058 : Forces 14 118 13 [1,3,0,8,12,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step145687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145689⟩, True.intro⟩, True.intro⟩, step145690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106059 : Forces 14 118 13 [1,3,0,8,0,10,12,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106060 : Forces 14 118 13 [1,3,0,8,0,10,0,6,9,12,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61343 : Forces 14 118 12 [1,3,0,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step106056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106057⟩, True.intro⟩, step106058⟩, True.intro⟩, step106059⟩, True.intro⟩, True.intro⟩, step106060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32543 : Forces 14 118 11 [1,3,0,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61339⟩, True.intro⟩, step61340⟩, True.intro⟩, step61341⟩, True.intro⟩, True.intro⟩, step61342⟩, step61343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61344 : Forces 14 118 12 [1,3,0,8,0,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61345 : Forces 14 118 12 [1,3,11,8,0,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106061 : Forces 14 118 13 [1,3,0,8,11,0,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106062 : Forces 14 118 13 [1,3,12,8,11,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145691 : Forces 14 118 14 [1,3,0,8,11,12,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145692 : Forces 14 118 14 [1,3,13,8,11,12,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step145693 : Forces 14 118 14 [1,3,0,8,11,12,10,6,9,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step166585 : Forces 14 118 15 [1,3,0,8,11,12,10,6,9,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166586 : Forces 14 118 15 [1,3,14,8,11,12,10,6,9,0,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166587 : Forces 14 118 15 [1,3,0,8,11,12,10,6,9,14,13,5,2] [] Required := by
  refine collision 3 7 8 12 41 ?_
  decide +kernel

theorem step145694 : Forces 14 118 14 [1,3,0,8,11,12,10,6,9,0,13,5,2] [] Required := by
  refine splitGap ?_ step166585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106063 : Forces 14 118 13 [1,3,0,8,11,12,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145693⟩, step145694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145695 : Forces 14 118 14 [1,3,0,8,11,0,10,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145696 : Forces 14 118 14 [1,3,13,8,11,0,10,6,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step145697 : Forces 14 118 14 [1,3,0,8,11,13,10,6,9,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145698 : Forces 14 118 14 [1,3,0,8,11,0,10,6,9,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106064 : Forces 14 118 13 [1,3,0,8,11,0,10,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step145695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145696⟩, True.intro⟩, True.intro⟩, step145697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106065 : Forces 14 118 13 [1,3,0,8,11,0,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61346 : Forces 14 118 12 [1,3,0,8,11,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106062⟩, True.intro⟩, True.intro⟩, step106063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106064⟩, step106065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106066 : Forces 14 118 13 [1,3,0,8,0,11,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106067 : Forces 14 118 13 [1,3,12,8,0,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145699 : Forces 14 118 14 [1,3,0,8,12,11,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145700 : Forces 14 118 14 [1,3,13,8,12,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step145701 : Forces 14 118 14 [1,3,0,8,12,11,10,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145702 : Forces 14 118 14 [1,3,0,8,12,11,10,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106068 : Forces 14 118 13 [1,3,0,8,12,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145701⟩, step145702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106069 : Forces 14 118 13 [1,3,0,8,0,11,10,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step145703 : Forces 14 118 14 [1,3,0,8,0,11,10,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145704 : Forces 14 118 14 [1,3,13,8,0,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145705 : Forces 14 118 14 [1,3,0,8,13,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step145706 : Forces 14 118 14 [1,3,0,8,0,11,10,6,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106070 : Forces 14 118 13 [1,3,0,8,0,11,10,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step145703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145704⟩, True.intro⟩, step145705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61347 : Forces 14 118 12 [1,3,0,8,0,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106067⟩, True.intro⟩, step106068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106069⟩, step106070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106071 : Forces 14 118 13 [1,3,0,8,0,0,10,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106072 : Forces 14 118 13 [1,3,12,8,0,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106073 : Forces 14 118 13 [1,3,0,8,12,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145707 : Forces 14 118 14 [1,3,0,8,0,12,10,6,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145708 : Forces 14 118 14 [1,3,13,8,0,12,10,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step145709 : Forces 14 118 14 [1,3,0,8,13,12,10,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step145710 : Forces 14 118 14 [1,3,0,8,0,12,10,6,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106074 : Forces 14 118 13 [1,3,0,8,0,12,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step145707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145708⟩, True.intro⟩, step145709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106075 : Forces 14 118 13 [1,3,0,8,0,0,10,6,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step61348 : Forces 14 118 12 [1,3,0,8,0,0,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106072⟩, True.intro⟩, step106073⟩, step106074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61349 : Forces 14 118 12 [1,3,0,8,0,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32544 : Forces 14 118 11 [1,3,0,8,0,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61345⟩, True.intro⟩, step61346⟩, step61347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61348⟩, step61349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61350 : Forces 14 118 12 [1,3,0,8,0,0,0,6,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step61351 : Forces 14 118 12 [1,3,11,8,0,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step61352 : Forces 14 118 12 [1,3,0,8,11,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step106076 : Forces 14 118 13 [1,3,0,8,0,11,0,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106077 : Forces 14 118 13 [1,3,12,8,0,11,0,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106078 : Forces 14 118 13 [1,3,0,8,12,11,0,6,9,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step145711 : Forces 14 118 14 [1,3,0,8,0,11,12,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145712 : Forces 14 118 14 [1,3,13,8,0,11,12,6,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145713 : Forces 14 118 14 [1,3,0,8,13,11,12,6,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145714 : Forces 14 118 14 [1,3,0,8,0,11,12,6,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106079 : Forces 14 118 13 [1,3,0,8,0,11,12,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step145711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145712⟩, True.intro⟩, step145713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106080 : Forces 14 118 13 [1,3,0,8,0,11,0,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61353 : Forces 14 118 12 [1,3,0,8,0,11,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step106076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106077⟩, True.intro⟩, step106078⟩, True.intro⟩, step106079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106081 : Forces 14 118 13 [1,3,0,8,0,0,11,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106082 : Forces 14 118 13 [1,3,12,8,0,0,11,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145715 : Forces 14 118 14 [1,3,0,8,12,0,11,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145716 : Forces 14 118 14 [1,3,13,8,12,0,11,6,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145717 : Forces 14 118 14 [1,3,0,8,12,13,11,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step145718 : Forces 14 118 14 [1,3,0,8,12,0,11,6,9,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106083 : Forces 14 118 13 [1,3,0,8,12,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step145715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145716⟩, True.intro⟩, True.intro⟩, step145717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145719 : Forces 14 118 14 [1,3,0,8,0,12,11,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145720 : Forces 14 118 14 [1,3,13,8,0,12,11,6,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145721 : Forces 14 118 14 [1,3,0,8,13,12,11,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step145722 : Forces 14 118 14 [1,3,0,8,0,12,11,6,9,10,13,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106084 : Forces 14 118 13 [1,3,0,8,0,12,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step145719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145720⟩, True.intro⟩, step145721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106085 : Forces 14 118 13 [1,3,0,8,0,0,11,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61354 : Forces 14 118 12 [1,3,0,8,0,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step106081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106082⟩, True.intro⟩, step106083⟩, step106084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61355 : Forces 14 118 12 [1,3,0,8,0,0,0,6,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32545 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step61350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61351⟩, True.intro⟩, step61352⟩, step61353⟩, step61354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32546 : Forces 14 118 11 [1,3,0,8,0,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17485 : Forces 14 118 10 [1,3,0,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32541⟩, True.intro⟩, step32542⟩, step32543⟩, step32544⟩, True.intro⟩, True.intro⟩, step32545⟩, step32546⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
