import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40427 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step40428 : Forces 14 118 11 [1,6,10,9,0,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0x6db35491aa4154d11ca40c51862883142),(271,p 0x6db354916a4134cf18a40c51852882942),(1081,p 0xdaa529229482679a2948),(270,p 0x6d529492679a2948)] ?_
  decide +kernel

theorem step77663 : Forces 14 118 12 [1,6,0,9,10,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77664 : Forces 14 118 12 [1,6,11,9,10,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step77665 : Forces 14 118 12 [1,6,0,9,10,11,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(753,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc24418820c2),(323,p 0x18b58739c18c6)] ?_
  decide +kernel

theorem step77666 : Forces 14 118 12 [1,6,0,9,10,0,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77667 : Forces 14 118 12 [1,6,0,9,10,0,0,8,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77668 : Forces 14 118 12 [1,6,0,9,10,0,0,8,4,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40429 : Forces 14 118 11 [1,6,0,9,10,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77664⟩, True.intro⟩, True.intro⟩, step77665⟩, step77666⟩, True.intro⟩, True.intro⟩, step77667⟩, step77668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77669 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157199 : Forces 14 118 14 [1,6,11,9,0,10,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step157200 : Forces 14 118 14 [1,6,11,9,13,10,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939439c8),(666,p 0x6d529492639cc)] ?_
  decide +kernel

theorem step157201 : Forces 14 118 14 [1,6,11,9,0,10,13,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step157202 : Forces 14 118 14 [1,6,11,9,0,10,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157203 : Forces 14 118 14 [1,6,11,9,0,10,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step125751 : Forces 14 118 13 [1,6,11,9,0,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157200⟩, True.intro⟩, step157201⟩, True.intro⟩, True.intro⟩, step157202⟩, step157203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77670 : Forces 14 118 12 [1,6,11,9,0,10,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125751
  decide +kernel

theorem step77671 : Forces 14 118 12 [1,6,0,9,11,10,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step157204 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157205 : Forces 14 118 14 [1,6,13,9,0,10,11,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157206 : Forces 14 118 14 [1,6,0,9,13,10,11,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step157207 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,13,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step172094 : Forces 14 118 15 [1,6,0,9,0,10,11,8,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172095 : Forces 14 118 15 [1,6,14,9,0,10,11,8,4,0,13,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step172096 : Forces 14 118 15 [1,6,0,9,14,10,11,8,4,0,13,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step172097 : Forces 14 118 15 [1,6,0,9,0,10,11,8,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157208 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172095⟩, True.intro⟩, step172096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125752 : Forces 14 118 13 [1,6,0,9,0,10,11,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157205⟩, True.intro⟩, step157206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157207⟩, step157208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77672 : Forces 14 118 12 [1,6,0,9,0,10,11,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125752
  decide +kernel

theorem step77673 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77674 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,0,11,3,2] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step40430 : Forces 14 118 11 [1,6,0,9,0,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77670⟩, True.intro⟩, step77671⟩, True.intro⟩, step77672⟩, True.intro⟩, True.intro⟩, step77673⟩, step77674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77675 : Forces 14 118 12 [1,6,0,9,0,0,10,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77676 : Forces 14 118 12 [1,6,11,9,0,0,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step157209 : Forces 14 118 14 [1,6,0,9,11,0,10,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step157210 : Forces 14 118 14 [1,6,13,9,11,0,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step172098 : Forces 14 118 15 [1,6,0,9,11,13,10,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step172099 : Forces 14 118 15 [1,6,14,9,11,13,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step172100 : Forces 14 118 15 [1,6,0,9,11,13,10,8,4,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step180055 : Forces 14 118 16 [1,6,0,9,11,13,10,8,4,0,14,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180056 : Forces 14 118 16 [1,6,15,9,11,13,10,8,4,0,14,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step180057 : Forces 14 118 16 [1,6,0,9,11,13,10,8,4,15,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step172101 : Forces 14 118 15 [1,6,0,9,11,13,10,8,4,0,14,3,2] [] Required := by
  refine splitGap ?_ step180055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157211 : Forces 14 118 14 [1,6,0,9,11,13,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172100⟩, step172101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157212 : Forces 14 118 14 [1,6,0,9,11,0,10,8,4,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step157213 : Forces 14 118 14 [1,6,0,9,11,0,10,8,4,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step125753 : Forces 14 118 13 [1,6,0,9,11,0,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157210⟩, True.intro⟩, True.intro⟩, step157211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157212⟩, step157213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77677 : Forces 14 118 12 [1,6,0,9,11,0,10,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125753
  decide +kernel

theorem step157214 : Forces 14 118 14 [1,6,0,9,0,11,10,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157215 : Forces 14 118 14 [1,6,13,9,0,11,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step157216 : Forces 14 118 14 [1,6,0,9,13,11,10,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step157217 : Forces 14 118 14 [1,6,0,9,0,11,10,8,4,13,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step157218 : Forces 14 118 14 [1,6,0,9,0,11,10,8,4,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step125754 : Forces 14 118 13 [1,6,0,9,0,11,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157215⟩, True.intro⟩, step157216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157217⟩, step157218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77678 : Forces 14 118 12 [1,6,0,9,0,11,10,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125754
  decide +kernel

theorem step77679 : Forces 14 118 12 [1,6,0,9,0,0,10,8,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step77680 : Forces 14 118 12 [1,6,0,9,0,0,10,8,4,0,11,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step40431 : Forces 14 118 11 [1,6,0,9,0,0,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77676⟩, True.intro⟩, step77677⟩, step77678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77679⟩, step77680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40432 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,10,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad22d682a9a2394834518828c2),(167,p 0x6cd5a86ad22d682a99a31482c418820c2),(500,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40433 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,0,10,3,2] [] Required := by
  refine priced 9997 [(263,p 0x366a9235482a9a6394834518828c2),(395,p 0x366a9235482a99e31482c518828c2),(131,p 0x366a922d482a99e31482c418820c2),(2895,p 0xf34529418c6)] ?_
  decide +kernel

theorem step21645 : Forces 14 118 10 [1,6,0,9,0,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40428⟩, True.intro⟩, step40429⟩, step40430⟩, step40431⟩, True.intro⟩, True.intro⟩, step40432⟩, step40433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40434 : Forces 14 118 11 [1,6,0,0,9,0,0,8,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step77681 : Forces 14 118 12 [1,6,10,0,9,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77682 : Forces 14 118 12 [1,6,10,11,9,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step157219 : Forces 14 118 14 [1,6,10,0,9,11,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step157220 : Forces 14 118 14 [1,6,10,13,9,11,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939439c8),(666,p 0x6d529492639cc)] ?_
  decide +kernel

theorem step172102 : Forces 14 118 15 [1,6,10,0,9,11,13,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step172103 : Forces 14 118 15 [1,6,10,14,9,11,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step172104 : Forces 14 118 15 [1,6,10,0,9,11,13,8,4,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172105 : Forces 14 118 15 [1,6,10,0,9,11,13,8,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157221 : Forces 14 118 14 [1,6,10,0,9,11,13,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172104⟩, step172105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157222 : Forces 14 118 14 [1,6,10,0,9,11,0,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157223 : Forces 14 118 14 [1,6,10,0,9,11,0,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125755 : Forces 14 118 13 [1,6,10,0,9,11,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157220⟩, True.intro⟩, True.intro⟩, step157221⟩, True.intro⟩, True.intro⟩, step157222⟩, step157223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77683 : Forces 14 118 12 [1,6,10,0,9,11,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125755
  decide +kernel

theorem step77684 : Forces 14 118 12 [1,6,10,0,9,0,11,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a40f18c5162106)] ?_
  decide +kernel

theorem step77685 : Forces 14 118 12 [1,6,10,0,9,0,0,8,4,11,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step77686 : Forces 14 118 12 [1,6,10,0,9,0,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40435 : Forces 14 118 11 [1,6,10,0,9,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77682⟩, True.intro⟩, step77683⟩, step77684⟩, True.intro⟩, True.intro⟩, step77685⟩, step77686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77687 : Forces 14 118 12 [1,6,0,10,9,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77688 : Forces 14 118 12 [1,6,11,10,9,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step77689 : Forces 14 118 12 [1,6,0,10,9,11,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step77690 : Forces 14 118 12 [1,6,0,10,9,0,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77691 : Forces 14 118 12 [1,6,0,10,9,0,0,8,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77692 : Forces 14 118 12 [1,6,0,10,9,0,0,8,4,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40436 : Forces 14 118 11 [1,6,0,10,9,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77688⟩, True.intro⟩, True.intro⟩, step77689⟩, step77690⟩, True.intro⟩, True.intro⟩, step77691⟩, step77692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77693 : Forces 14 118 12 [1,6,0,0,9,10,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step157224 : Forces 14 118 14 [1,6,11,0,9,10,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step157225 : Forces 14 118 14 [1,6,11,13,9,10,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939439c8),(666,p 0x6d529492639cc)] ?_
  decide +kernel

theorem step172106 : Forces 14 118 15 [1,6,11,0,9,10,13,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step172107 : Forces 14 118 15 [1,6,11,14,9,10,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step172108 : Forces 14 118 15 [1,6,11,0,9,10,13,8,4,14,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step172109 : Forces 14 118 15 [1,6,11,0,9,10,13,8,4,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step157226 : Forces 14 118 14 [1,6,11,0,9,10,13,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172108⟩, step172109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157227 : Forces 14 118 14 [1,6,11,0,9,10,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157228 : Forces 14 118 14 [1,6,11,0,9,10,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step125756 : Forces 14 118 13 [1,6,11,0,9,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157225⟩, True.intro⟩, True.intro⟩, step157226⟩, True.intro⟩, True.intro⟩, step157227⟩, step157228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77694 : Forces 14 118 12 [1,6,11,0,9,10,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125756
  decide +kernel

theorem step77695 : Forces 14 118 12 [1,6,0,11,9,10,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step77696 : Forces 14 118 12 [1,6,0,0,9,10,11,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77697 : Forces 14 118 12 [1,6,0,0,9,10,0,8,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77698 : Forces 14 118 12 [1,6,0,0,9,10,0,8,4,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step40437 : Forces 14 118 11 [1,6,0,0,9,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77694⟩, step77695⟩, True.intro⟩, True.intro⟩, step77696⟩, True.intro⟩, True.intro⟩, step77697⟩, step77698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40438 : Forces 14 118 11 [1,6,0,0,9,0,10,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40439 : Forces 14 118 11 [1,6,0,0,9,0,0,8,4,10,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40440 : Forces 14 118 11 [1,6,0,0,9,0,0,8,4,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x366a9235482a992628f34518828c2),(1539,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step21646 : Forces 14 118 10 [1,6,0,0,9,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40435⟩, step40436⟩, True.intro⟩, step40437⟩, step40438⟩, True.intro⟩, True.intro⟩, step40439⟩, step40440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40441 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step77699 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step157229 : Forces 14 118 14 [1,6,10,11,0,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172110 : Forces 14 118 15 [1,6,10,11,13,9,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172111 : Forces 14 118 15 [1,6,10,11,13,9,14,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step172112 : Forces 14 118 15 [1,6,10,11,13,9,0,8,4,14,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x1b356a1ab48d5a0a94730939439c8),(1,p 0x1b2d6a2241cc)] ?_
  decide +kernel

theorem step172113 : Forces 14 118 15 [1,6,10,11,13,9,0,8,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157230 : Forces 14 118 14 [1,6,10,11,13,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172111⟩, True.intro⟩, True.intro⟩, step172112⟩, step172113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157231 : Forces 14 118 14 [1,6,10,11,0,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157232 : Forces 14 118 14 [1,6,10,11,0,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157233 : Forces 14 118 14 [1,6,10,11,0,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125757 : Forces 14 118 13 [1,6,10,11,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157230⟩, True.intro⟩, step157231⟩, True.intro⟩, True.intro⟩, step157232⟩, step157233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77700 : Forces 14 118 12 [1,6,10,11,0,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125757
  decide +kernel

theorem step157234 : Forces 14 118 14 [1,6,10,0,11,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step172114 : Forces 14 118 15 [1,6,10,13,11,9,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172115 : Forces 14 118 15 [1,6,10,13,11,9,14,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step172116 : Forces 14 118 15 [1,6,10,13,11,9,0,8,4,14,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939441c8)] ?_
  decide +kernel

theorem step172117 : Forces 14 118 15 [1,6,10,13,11,9,0,8,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157235 : Forces 14 118 14 [1,6,10,13,11,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172115⟩, True.intro⟩, True.intro⟩, step172116⟩, step172117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172118 : Forces 14 118 15 [1,6,10,0,11,9,13,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step172119 : Forces 14 118 15 [1,6,10,14,11,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step172120 : Forces 14 118 15 [1,6,10,0,11,9,13,8,4,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172121 : Forces 14 118 15 [1,6,10,0,11,9,13,8,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157236 : Forces 14 118 14 [1,6,10,0,11,9,13,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172120⟩, step172121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157237 : Forces 14 118 14 [1,6,10,0,11,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157238 : Forces 14 118 14 [1,6,10,0,11,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125758 : Forces 14 118 13 [1,6,10,0,11,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157235⟩, True.intro⟩, True.intro⟩, step157236⟩, True.intro⟩, True.intro⟩, step157237⟩, step157238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77701 : Forces 14 118 12 [1,6,10,0,11,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125758
  decide +kernel

theorem step77702 : Forces 14 118 12 [1,6,10,0,0,9,11,8,4,0,0,3,2] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520528e29462678c41862083102),(256,p 0xdaa529229481a58841842082102),(1026,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step77703 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,11,0,3,2] [] Required := by
  refine priced 196 [(8,p 0x366ad435691ab41528e62688c41862083102),(5,p 0x366ad435691ab41528e62268c41852082902),(4,p 0x1b356a16b49524e61e68841842082102),(2,p 0xd9ab51320e61a58841842082102)] ?_
  decide +kernel

theorem step77704 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40442 : Forces 14 118 11 [1,6,10,0,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77700⟩, step77701⟩, True.intro⟩, step77702⟩, True.intro⟩, True.intro⟩, step77703⟩, step77704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77705 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157239 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172122 : Forces 14 118 15 [1,6,11,10,13,9,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172123 : Forces 14 118 15 [1,6,11,10,13,9,14,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step172124 : Forces 14 118 15 [1,6,11,10,13,9,0,8,4,14,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step172125 : Forces 14 118 15 [1,6,11,10,13,9,0,8,4,0,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step157240 : Forces 14 118 14 [1,6,11,10,13,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172123⟩, True.intro⟩, True.intro⟩, step172124⟩, step172125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157241 : Forces 14 118 14 [1,6,11,10,0,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157242 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157243 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step125759 : Forces 14 118 13 [1,6,11,10,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157240⟩, True.intro⟩, step157241⟩, True.intro⟩, True.intro⟩, step157242⟩, step157243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77706 : Forces 14 118 12 [1,6,11,10,0,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125759
  decide +kernel

theorem step77707 : Forces 14 118 12 [1,6,0,10,11,9,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step157244 : Forces 14 118 14 [1,6,0,10,0,9,11,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157245 : Forces 14 118 14 [1,6,13,10,0,9,11,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step157246 : Forces 14 118 14 [1,6,0,10,13,9,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step157247 : Forces 14 118 14 [1,6,0,10,0,9,11,8,4,13,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step172126 : Forces 14 118 15 [1,6,0,10,0,9,11,8,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172127 : Forces 14 118 15 [1,6,14,10,0,9,11,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step172128 : Forces 14 118 15 [1,6,0,10,14,9,11,8,4,0,13,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step172129 : Forces 14 118 15 [1,6,0,10,0,9,11,8,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157248 : Forces 14 118 14 [1,6,0,10,0,9,11,8,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172127⟩, True.intro⟩, step172128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125760 : Forces 14 118 13 [1,6,0,10,0,9,11,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157245⟩, True.intro⟩, step157246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157247⟩, step157248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77708 : Forces 14 118 12 [1,6,0,10,0,9,11,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125760
  decide +kernel

theorem step77709 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77710 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,0,11,3,2] [] Required := by
  refine priced 10005 [(435,p 0x1b35491aa41524e622394834518828c2),(435,p 0x1b354916a41324e61e31482c418820c2),(2608,p 0xe738529418c6)] ?_
  decide +kernel

theorem step40443 : Forces 14 118 11 [1,6,0,10,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77706⟩, True.intro⟩, step77707⟩, True.intro⟩, step77708⟩, True.intro⟩, True.intro⟩, step77709⟩, step77710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77711 : Forces 14 118 12 [1,6,0,0,10,9,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step157249 : Forces 14 118 14 [1,6,11,0,10,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step172130 : Forces 14 118 15 [1,6,11,13,10,9,0,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172131 : Forces 14 118 15 [1,6,11,13,10,9,14,8,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step172132 : Forces 14 118 15 [1,6,11,13,10,9,0,8,4,14,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step172133 : Forces 14 118 15 [1,6,11,13,10,9,0,8,4,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step157250 : Forces 14 118 14 [1,6,11,13,10,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172131⟩, True.intro⟩, True.intro⟩, step172132⟩, step172133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172134 : Forces 14 118 15 [1,6,11,0,10,9,13,8,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step172135 : Forces 14 118 15 [1,6,11,14,10,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step172136 : Forces 14 118 15 [1,6,11,0,10,9,13,8,4,14,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step172137 : Forces 14 118 15 [1,6,11,0,10,9,13,8,4,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step157251 : Forces 14 118 14 [1,6,11,0,10,9,13,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172136⟩, step172137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157252 : Forces 14 118 14 [1,6,11,0,10,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157253 : Forces 14 118 14 [1,6,11,0,10,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step125761 : Forces 14 118 13 [1,6,11,0,10,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157250⟩, True.intro⟩, True.intro⟩, step157251⟩, True.intro⟩, True.intro⟩, step157252⟩, step157253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77712 : Forces 14 118 12 [1,6,11,0,10,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125761
  decide +kernel

theorem step77713 : Forces 14 118 12 [1,6,0,11,10,9,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step77714 : Forces 14 118 12 [1,6,0,0,10,9,11,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77715 : Forces 14 118 12 [1,6,0,0,10,9,0,8,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77716 : Forces 14 118 12 [1,6,0,0,10,9,0,8,4,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step40444 : Forces 14 118 11 [1,6,0,0,10,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77712⟩, step77713⟩, True.intro⟩, True.intro⟩, step77714⟩, True.intro⟩, True.intro⟩, step77715⟩, step77716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77717 : Forces 14 118 12 [1,6,0,0,0,9,10,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step77718 : Forces 14 118 12 [1,6,11,0,0,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step157254 : Forces 14 118 14 [1,6,0,11,0,9,10,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157255 : Forces 14 118 14 [1,6,13,11,0,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step157256 : Forces 14 118 14 [1,6,0,11,13,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step157257 : Forces 14 118 14 [1,6,0,11,0,9,10,8,4,13,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step157258 : Forces 14 118 14 [1,6,0,11,0,9,10,8,4,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step125762 : Forces 14 118 13 [1,6,0,11,0,9,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157255⟩, True.intro⟩, step157256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157257⟩, step157258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77719 : Forces 14 118 12 [1,6,0,11,0,9,10,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125762
  decide +kernel

theorem step77720 : Forces 14 118 12 [1,6,0,0,11,9,10,8,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step77721 : Forces 14 118 12 [1,6,0,0,0,9,10,8,4,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77722 : Forces 14 118 12 [1,6,0,0,0,9,10,8,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step40445 : Forces 14 118 11 [1,6,0,0,0,9,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77718⟩, step77719⟩, step77720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77721⟩, step77722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40446 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40447 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x366a922d482649cc3cd2c418820c2),(3,p 0x739c59218c6)] ?_
  decide +kernel

theorem step21647 : Forces 14 118 10 [1,6,0,0,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40442⟩, step40443⟩, step40444⟩, True.intro⟩, step40445⟩, True.intro⟩, True.intro⟩, step40446⟩, step40447⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
