import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32673 : Forces 14 118 11 [1,3,0,0,0,9,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32674 : Forces 14 118 11 [1,3,10,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step61806 : Forces 14 118 12 [1,3,0,10,0,9,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61807 : Forces 14 118 12 [1,3,11,10,0,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107045 : Forces 14 118 13 [1,3,0,10,11,9,8,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step107046 : Forces 14 118 13 [1,3,12,10,11,9,8,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c),(2,p 0x6db54a4a04a4e),(2,p 0x36aa64a50)] ?_
  decide +kernel

theorem step146543 : Forces 14 118 14 [1,3,0,10,11,9,8,6,12,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146544 : Forces 14 118 14 [1,3,13,10,11,9,8,6,12,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step146545 : Forces 14 118 14 [1,3,0,10,11,9,8,6,12,13,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad22c418820c2)] ?_
  decide +kernel

theorem step146546 : Forces 14 118 14 [1,3,0,10,11,9,8,6,12,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107047 : Forces 14 118 13 [1,3,0,10,11,9,8,6,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step146543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146545⟩, step146546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146547 : Forces 14 118 14 [1,3,0,10,11,9,8,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146548 : Forces 14 118 14 [1,3,13,10,11,9,8,6,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step146549 : Forces 14 118 14 [1,3,0,10,11,9,8,6,13,12,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad22c418820c2)] ?_
  decide +kernel

theorem step146550 : Forces 14 118 14 [1,3,0,10,11,9,8,6,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107048 : Forces 14 118 13 [1,3,0,10,11,9,8,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146549⟩, True.intro⟩, step146550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107049 : Forces 14 118 13 [1,3,0,10,11,9,8,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61808 : Forces 14 118 12 [1,3,0,10,11,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step107045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107047⟩, step107048⟩, step107049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61809 : Forces 14 118 12 [1,3,0,10,0,9,8,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step107050 : Forces 14 118 13 [1,3,0,10,0,9,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107051 : Forces 14 118 13 [1,3,12,10,0,9,8,6,0,11,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a2a5250292712930f18a40a51852882942),(937,p 0x366ad454a4a04a4e3c62902946),(625,p 0x1b2d6a2a525025271a2948)] ?_
  decide +kernel

theorem step146551 : Forces 14 118 14 [1,3,0,10,12,9,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146552 : Forces 14 118 14 [1,3,13,10,12,9,8,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step146553 : Forces 14 118 14 [1,3,0,10,12,9,8,6,13,11,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad22c418820c2)] ?_
  decide +kernel

theorem step146554 : Forces 14 118 14 [1,3,0,10,12,9,8,6,0,11,13,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107052 : Forces 14 118 13 [1,3,0,10,12,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146553⟩, True.intro⟩, step146554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107053 : Forces 14 118 13 [1,3,0,10,0,9,8,6,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step107054 : Forces 14 118 13 [1,3,0,10,0,9,8,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61810 : Forces 14 118 12 [1,3,0,10,0,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step107050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107051⟩, True.intro⟩, step107052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107053⟩, True.intro⟩, step107054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107055 : Forces 14 118 13 [1,3,0,10,0,9,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107056 : Forces 14 118 13 [1,3,12,10,0,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146555 : Forces 14 118 14 [1,3,0,10,12,9,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146556 : Forces 14 118 14 [1,3,13,10,12,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step176813 : Forces 14 118 16 [1,3,0,10,12,9,8,6,13,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176814 : Forces 14 118 16 [1,3,15,10,12,9,8,6,13,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step176815 : Forces 14 118 16 [1,3,0,10,12,9,8,6,13,15,11,5,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step166667 : Forces 14 118 15 [1,3,0,10,12,9,8,6,13,0,11,5,2] [] Required := by
  refine splitGap ?_ step176813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146557 : Forces 14 118 14 [1,3,0,10,12,9,8,6,13,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step166667
  decide +kernel

theorem step146558 : Forces 14 118 14 [1,3,0,10,12,9,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107057 : Forces 14 118 13 [1,3,0,10,12,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step146555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146557⟩, step146558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107058 : Forces 14 118 13 [1,3,0,10,0,9,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step107059 : Forces 14 118 13 [1,3,0,10,0,9,8,6,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step61811 : Forces 14 118 12 [1,3,0,10,0,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step107055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107056⟩, True.intro⟩, step107057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107058⟩, step107059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32675 : Forces 14 118 11 [1,3,0,10,0,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61807⟩, True.intro⟩, step61808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61809⟩, step61810⟩, step61811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61812 : Forces 14 118 12 [1,3,0,0,10,9,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61813 : Forces 14 118 12 [1,3,11,0,10,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107060 : Forces 14 118 13 [1,3,0,11,10,9,8,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step107061 : Forces 14 118 13 [1,3,12,11,10,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step146559 : Forces 14 118 14 [1,3,0,11,10,9,8,6,12,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146560 : Forces 14 118 14 [1,3,13,11,10,9,8,6,12,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146561 : Forces 14 118 14 [1,3,0,11,10,9,8,6,12,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step146562 : Forces 14 118 14 [1,3,0,11,10,9,8,6,12,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step107062 : Forces 14 118 13 [1,3,0,11,10,9,8,6,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step146559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146561⟩, step146562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146563 : Forces 14 118 14 [1,3,0,11,10,9,8,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146564 : Forces 14 118 14 [1,3,13,11,10,9,8,6,0,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146565 : Forces 14 118 14 [1,3,0,11,10,9,8,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146566 : Forces 14 118 14 [1,3,0,11,10,9,8,6,0,12,13,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step107063 : Forces 14 118 13 [1,3,0,11,10,9,8,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146565⟩, True.intro⟩, step146566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107064 : Forces 14 118 13 [1,3,0,11,10,9,8,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61814 : Forces 14 118 12 [1,3,0,11,10,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step107060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107062⟩, step107063⟩, step107064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61815 : Forces 14 118 12 [1,3,0,0,10,9,8,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step107065 : Forces 14 118 13 [1,3,0,0,10,9,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step107066 : Forces 14 118 13 [1,3,12,0,10,9,8,6,0,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step146567 : Forces 14 118 14 [1,3,0,12,10,9,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146568 : Forces 14 118 14 [1,3,13,12,10,9,8,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step146569 : Forces 14 118 14 [1,3,0,12,10,9,8,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146570 : Forces 14 118 14 [1,3,0,12,10,9,8,6,0,11,13,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107067 : Forces 14 118 13 [1,3,0,12,10,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146569⟩, True.intro⟩, step146570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107068 : Forces 14 118 13 [1,3,0,0,10,9,8,6,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step107069 : Forces 14 118 13 [1,3,0,0,10,9,8,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61816 : Forces 14 118 12 [1,3,0,0,10,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step107065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107066⟩, step107067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107068⟩, True.intro⟩, step107069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107070 : Forces 14 118 13 [1,3,0,0,10,9,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step107071 : Forces 14 118 13 [1,3,12,0,10,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146571 : Forces 14 118 14 [1,3,0,12,10,9,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146572 : Forces 14 118 14 [1,3,13,12,10,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146573 : Forces 14 118 14 [1,3,0,12,10,9,8,6,13,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146574 : Forces 14 118 14 [1,3,0,12,10,9,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107072 : Forces 14 118 13 [1,3,0,12,10,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step146571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146573⟩, step146574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107073 : Forces 14 118 13 [1,3,0,0,10,9,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step107074 : Forces 14 118 13 [1,3,0,0,10,9,8,6,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step61817 : Forces 14 118 12 [1,3,0,0,10,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step107070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107071⟩, step107072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107073⟩, step107074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32676 : Forces 14 118 11 [1,3,0,0,10,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61813⟩, step61814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61815⟩, step61816⟩, step61817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61818 : Forces 14 118 12 [1,3,0,0,0,9,8,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61819 : Forces 14 118 12 [1,3,11,0,0,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107075 : Forces 14 118 13 [1,3,0,11,0,9,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107076 : Forces 14 118 13 [1,3,12,11,0,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107077 : Forces 14 118 13 [1,3,0,11,12,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step107078 : Forces 14 118 13 [1,3,0,11,0,9,8,6,10,12,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a22314824418820c2)] ?_
  decide +kernel

theorem step107079 : Forces 14 118 13 [1,3,0,11,0,9,8,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61820 : Forces 14 118 12 [1,3,0,11,0,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step107075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107076⟩, True.intro⟩, step107077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107078⟩, step107079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107080 : Forces 14 118 13 [1,3,0,0,11,9,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107081 : Forces 14 118 13 [1,3,12,0,11,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107082 : Forces 14 118 13 [1,3,0,12,11,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step107083 : Forces 14 118 13 [1,3,0,0,11,9,8,6,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step107084 : Forces 14 118 13 [1,3,0,0,11,9,8,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61821 : Forces 14 118 12 [1,3,0,0,11,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step107080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107081⟩, step107082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107083⟩, step107084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61822 : Forces 14 118 12 [1,3,0,0,0,9,8,6,10,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444d24418820c2)] ?_
  decide +kernel

theorem step61823 : Forces 14 118 12 [1,3,0,0,0,9,8,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32677 : Forces 14 118 11 [1,3,0,0,0,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61819⟩, step61820⟩, step61821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61822⟩, step61823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61824 : Forces 14 118 12 [1,3,0,0,0,9,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step61825 : Forces 14 118 12 [1,3,11,0,0,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107085 : Forces 14 118 13 [1,3,0,11,0,9,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107086 : Forces 14 118 13 [1,3,12,11,0,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step107087 : Forces 14 118 13 [1,3,0,11,12,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step107088 : Forces 14 118 13 [1,3,0,11,0,9,8,6,12,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a22314824418820c2)] ?_
  decide +kernel

theorem step107089 : Forces 14 118 13 [1,3,0,11,0,9,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61826 : Forces 14 118 12 [1,3,0,11,0,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step107085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107086⟩, True.intro⟩, step107087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107088⟩, True.intro⟩, step107089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107090 : Forces 14 118 13 [1,3,0,0,11,9,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146575 : Forces 14 118 14 [1,3,12,0,11,9,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146576 : Forces 14 118 14 [1,3,12,13,11,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step146577 : Forces 14 118 14 [1,3,12,0,11,9,8,6,13,10,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step146578 : Forces 14 118 14 [1,3,12,0,11,9,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107091 : Forces 14 118 13 [1,3,12,0,11,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146577⟩, True.intro⟩, step146578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107092 : Forces 14 118 13 [1,3,0,12,11,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step107093 : Forces 14 118 13 [1,3,0,0,11,9,8,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step107094 : Forces 14 118 13 [1,3,0,0,11,9,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61827 : Forces 14 118 12 [1,3,0,0,11,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step107090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107091⟩, step107092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107093⟩, True.intro⟩, step107094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61828 : Forces 14 118 12 [1,3,0,0,0,9,8,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step61829 : Forces 14 118 12 [1,3,0,0,0,9,8,6,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step32678 : Forces 14 118 11 [1,3,0,0,0,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61825⟩, step61826⟩, step61827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61828⟩, True.intro⟩, step61829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32679 : Forces 14 118 11 [1,3,0,0,0,9,8,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17508 : Forces 14 118 10 [1,3,0,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32674⟩, step32675⟩, step32676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32677⟩, step32678⟩, step32679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32680 : Forces 14 118 11 [1,3,0,0,0,0,8,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step32681 : Forces 14 118 11 [1,3,10,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step61830 : Forces 14 118 12 [1,3,0,10,0,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61831 : Forces 14 118 12 [1,3,11,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107095 : Forces 14 118 13 [1,3,0,10,11,0,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107096 : Forces 14 118 13 [1,3,12,10,11,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107097 : Forces 14 118 13 [1,3,0,10,11,12,8,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step107098 : Forces 14 118 13 [1,3,0,10,11,0,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146579 : Forces 14 118 14 [1,3,0,10,11,0,8,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146580 : Forces 14 118 14 [1,3,13,10,11,0,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146581 : Forces 14 118 14 [1,3,0,10,11,13,8,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step146582 : Forces 14 118 14 [1,3,0,10,11,0,8,6,9,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step107099 : Forces 14 118 13 [1,3,0,10,11,0,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step146579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146580⟩, True.intro⟩, True.intro⟩, step146581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61832 : Forces 14 118 12 [1,3,0,10,11,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107096⟩, True.intro⟩, True.intro⟩, step107097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107098⟩, step107099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107100 : Forces 14 118 13 [1,3,0,10,0,11,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107101 : Forces 14 118 13 [1,3,12,10,0,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107102 : Forces 14 118 13 [1,3,0,10,12,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146583 : Forces 14 118 14 [1,3,0,10,0,11,8,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146584 : Forces 14 118 14 [1,3,13,10,0,11,8,6,9,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step146585 : Forces 14 118 14 [1,3,0,10,13,11,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146586 : Forces 14 118 14 [1,3,0,10,0,11,8,6,9,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step107103 : Forces 14 118 13 [1,3,0,10,0,11,8,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step146583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146584⟩, True.intro⟩, step146585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107104 : Forces 14 118 13 [1,3,0,10,0,11,8,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61833 : Forces 14 118 12 [1,3,0,10,0,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107101⟩, True.intro⟩, step107102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107103⟩, step107104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107105 : Forces 14 118 13 [1,3,0,10,0,0,8,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107106 : Forces 14 118 13 [1,3,12,10,0,0,8,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146587 : Forces 14 118 14 [1,3,0,10,12,0,8,6,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146588 : Forces 14 118 14 [1,3,13,10,12,0,8,6,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step146589 : Forces 14 118 14 [1,3,0,10,12,13,8,6,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step146590 : Forces 14 118 14 [1,3,0,10,12,0,8,6,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107107 : Forces 14 118 13 [1,3,0,10,12,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step146587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146588⟩, True.intro⟩, True.intro⟩, step146589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107108 : Forces 14 118 13 [1,3,0,10,0,12,8,6,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107109 : Forces 14 118 13 [1,3,0,10,0,0,8,6,9,11,12,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61834 : Forces 14 118 12 [1,3,0,10,0,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step107105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107106⟩, True.intro⟩, step107107⟩, step107108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107110 : Forces 14 118 13 [1,3,0,10,0,0,8,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step107111 : Forces 14 118 13 [1,3,12,10,0,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146591 : Forces 14 118 14 [1,3,0,10,12,0,8,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146592 : Forces 14 118 14 [1,3,13,10,12,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step185568 : Forces 14 118 18 [1,3,0,10,12,13,8,6,9,0,11,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185569 : Forces 14 118 18 [1,3,17,10,12,13,8,6,9,0,11,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step185570 : Forces 14 118 18 [1,3,0,10,12,13,8,6,9,17,11,5,2] [] Required := by
  refine collision 3 6 9 13 35 ?_
  decide +kernel

theorem step182674 : Forces 14 118 17 [1,3,0,10,12,13,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step185568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176816 : Forces 14 118 16 [1,3,0,10,12,13,8,6,9,0,11,5,2] [] Required := by
  refine advance 10 12 ?_ step182674
  decide +kernel

theorem step166668 : Forces 14 118 15 [1,3,0,10,12,13,8,6,9,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step176816
  decide +kernel

theorem step146593 : Forces 14 118 14 [1,3,0,10,12,13,8,6,9,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step166668
  decide +kernel

theorem step146594 : Forces 14 118 14 [1,3,0,10,12,0,8,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step107112 : Forces 14 118 13 [1,3,0,10,12,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step146591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146592⟩, True.intro⟩, True.intro⟩, step146593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146595 : Forces 14 118 14 [1,3,0,10,0,12,8,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146596 : Forces 14 118 14 [1,3,13,10,0,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146597 : Forces 14 118 14 [1,3,0,10,13,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146598 : Forces 14 118 14 [1,3,0,10,0,12,8,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step107113 : Forces 14 118 13 [1,3,0,10,0,12,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step146595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146596⟩, True.intro⟩, step146597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107114 : Forces 14 118 13 [1,3,0,10,0,0,8,6,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61835 : Forces 14 118 12 [1,3,0,10,0,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step107110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107111⟩, True.intro⟩, step107112⟩, step107113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32682 : Forces 14 118 11 [1,3,0,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61831⟩, True.intro⟩, step61832⟩, step61833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61834⟩, step61835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61836 : Forces 14 118 12 [1,3,0,0,10,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61837 : Forces 14 118 12 [1,3,11,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107115 : Forces 14 118 13 [1,3,0,11,10,0,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107116 : Forces 14 118 13 [1,3,12,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146599 : Forces 14 118 14 [1,3,0,11,10,12,8,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146600 : Forces 14 118 14 [1,3,13,11,10,12,8,6,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e),(2,p 0x1b6ca5245290),(2,p 0x365294)] ?_
  decide +kernel

theorem step146601 : Forces 14 118 14 [1,3,0,11,10,12,8,6,9,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step146602 : Forces 14 118 14 [1,3,0,11,10,12,8,6,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107117 : Forces 14 118 13 [1,3,0,11,10,12,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146601⟩, step146602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107118 : Forces 14 118 13 [1,3,0,11,10,0,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146603 : Forces 14 118 14 [1,3,0,11,10,0,8,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146604 : Forces 14 118 14 [1,3,13,11,10,0,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146605 : Forces 14 118 14 [1,3,0,11,10,13,8,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146606 : Forces 14 118 14 [1,3,0,11,10,0,8,6,9,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step107119 : Forces 14 118 13 [1,3,0,11,10,0,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step146603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146604⟩, True.intro⟩, True.intro⟩, step146605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61838 : Forces 14 118 12 [1,3,0,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107116⟩, True.intro⟩, True.intro⟩, step107117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107118⟩, step107119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107120 : Forces 14 118 13 [1,3,0,0,10,11,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107121 : Forces 14 118 13 [1,3,12,0,10,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146607 : Forces 14 118 14 [1,3,0,12,10,11,8,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146608 : Forces 14 118 14 [1,3,13,12,10,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146609 : Forces 14 118 14 [1,3,0,12,10,11,8,6,9,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146610 : Forces 14 118 14 [1,3,0,12,10,11,8,6,9,0,13,5,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40b51c528c34518828c2),(5,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step107122 : Forces 14 118 13 [1,3,0,12,10,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146609⟩, step146610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107123 : Forces 14 118 13 [1,3,0,0,10,11,8,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107124 : Forces 14 118 13 [1,3,0,0,10,11,8,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61839 : Forces 14 118 12 [1,3,0,0,10,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107121⟩, step107122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107123⟩, step107124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107125 : Forces 14 118 13 [1,3,0,0,10,0,8,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107126 : Forces 14 118 13 [1,3,12,0,10,0,8,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146611 : Forces 14 118 14 [1,3,0,12,10,0,8,6,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146612 : Forces 14 118 14 [1,3,13,12,10,0,8,6,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a45ad04c83143988),(1,p 0x6cd5a85ad24c83143188)] ?_
  decide +kernel

theorem step146613 : Forces 14 118 14 [1,3,0,12,10,13,8,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146614 : Forces 14 118 14 [1,3,0,12,10,0,8,6,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107127 : Forces 14 118 13 [1,3,0,12,10,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step146611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146612⟩, True.intro⟩, True.intro⟩, step146613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107128 : Forces 14 118 13 [1,3,0,0,10,12,8,6,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107129 : Forces 14 118 13 [1,3,0,0,10,0,8,6,9,11,12,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61840 : Forces 14 118 12 [1,3,0,0,10,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step107125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107126⟩, step107127⟩, True.intro⟩, step107128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107130 : Forces 14 118 13 [1,3,0,0,10,0,8,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step107131 : Forces 14 118 13 [1,3,12,0,10,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146615 : Forces 14 118 14 [1,3,0,12,10,0,8,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146616 : Forces 14 118 14 [1,3,13,12,10,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146617 : Forces 14 118 14 [1,3,0,12,10,13,8,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146618 : Forces 14 118 14 [1,3,0,12,10,0,8,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step107132 : Forces 14 118 13 [1,3,0,12,10,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step146615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146616⟩, True.intro⟩, True.intro⟩, step146617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107133 : Forces 14 118 13 [1,3,0,0,10,12,8,6,9,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5246a902d4714a31134518828c2),(5,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step107134 : Forces 14 118 13 [1,3,0,0,10,0,8,6,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61841 : Forces 14 118 12 [1,3,0,0,10,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step107130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107131⟩, step107132⟩, True.intro⟩, step107133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32683 : Forces 14 118 11 [1,3,0,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61837⟩, step61838⟩, True.intro⟩, step61839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61840⟩, step61841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61842 : Forces 14 118 12 [1,3,0,0,0,10,8,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61843 : Forces 14 118 12 [1,3,11,0,0,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107135 : Forces 14 118 13 [1,3,0,11,0,10,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107136 : Forces 14 118 13 [1,3,12,11,0,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107137 : Forces 14 118 13 [1,3,0,11,12,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step107138 : Forces 14 118 13 [1,3,0,11,0,10,8,6,9,12,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a22314824418820c2)] ?_
  decide +kernel

theorem step146619 : Forces 14 118 14 [1,3,0,11,0,10,8,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146620 : Forces 14 118 14 [1,3,13,11,0,10,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146621 : Forces 14 118 14 [1,3,0,11,13,10,8,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146622 : Forces 14 118 14 [1,3,0,11,0,10,8,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step107139 : Forces 14 118 13 [1,3,0,11,0,10,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step146619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146620⟩, True.intro⟩, step146621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61844 : Forces 14 118 12 [1,3,0,11,0,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107136⟩, True.intro⟩, step107137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107138⟩, step107139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107140 : Forces 14 118 13 [1,3,0,0,11,10,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107141 : Forces 14 118 13 [1,3,12,0,11,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107142 : Forces 14 118 13 [1,3,0,12,11,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step107143 : Forces 14 118 13 [1,3,0,0,11,10,8,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107144 : Forces 14 118 13 [1,3,0,0,11,10,8,6,9,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5246a902d4714a31134518828c2),(5,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step61845 : Forces 14 118 12 [1,3,0,0,11,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step107140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107141⟩, step107142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107143⟩, step107144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61846 : Forces 14 118 12 [1,3,0,0,0,10,8,6,9,11,0,5,2] [] Required := by
  refine priced 9997 [(370,p 0x6cd5a86ad24cf2c518828c2),(741,p 0x6cd5a85ad244d24418820c2),(370,p 0x365ad43cb24418820c2)] ?_
  decide +kernel

theorem step61847 : Forces 14 118 12 [1,3,0,0,0,10,8,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32684 : Forces 14 118 11 [1,3,0,0,0,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61843⟩, step61844⟩, step61845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61846⟩, step61847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61848 : Forces 14 118 12 [1,3,0,0,0,0,8,6,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61849 : Forces 14 118 12 [1,3,11,0,0,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107145 : Forces 14 118 13 [1,3,0,11,0,0,8,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107146 : Forces 14 118 13 [1,3,12,11,0,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107147 : Forces 14 118 13 [1,3,0,11,12,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146623 : Forces 14 118 14 [1,3,0,11,0,12,8,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146624 : Forces 14 118 14 [1,3,13,11,0,12,8,6,9,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step146625 : Forces 14 118 14 [1,3,0,11,13,12,8,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146626 : Forces 14 118 14 [1,3,0,11,0,12,8,6,9,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107148 : Forces 14 118 13 [1,3,0,11,0,12,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step146623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146624⟩, True.intro⟩, step146625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107149 : Forces 14 118 13 [1,3,0,11,0,0,8,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61850 : Forces 14 118 12 [1,3,0,11,0,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step107145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107146⟩, True.intro⟩, step107147⟩, step107148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107150 : Forces 14 118 13 [1,3,0,0,11,0,8,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107151 : Forces 14 118 13 [1,3,12,0,11,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107152 : Forces 14 118 13 [1,3,0,12,11,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step107153 : Forces 14 118 13 [1,3,0,0,11,12,8,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step107154 : Forces 14 118 13 [1,3,0,0,11,0,8,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61851 : Forces 14 118 12 [1,3,0,0,11,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step107150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107151⟩, step107152⟩, True.intro⟩, step107153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61852 : Forces 14 118 12 [1,3,0,0,0,11,8,6,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61853 : Forces 14 118 12 [1,3,0,0,0,0,8,6,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1344f34518828c2),(2,p 0x113cd24418820c2),(2,p 0xf3491c318818c2)] ?_
  decide +kernel

theorem step32685 : Forces 14 118 11 [1,3,0,0,0,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step61848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61849⟩, step61850⟩, step61851⟩, step61852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32686 : Forces 14 118 11 [1,3,0,0,0,0,8,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17509 : Forces 14 118 10 [1,3,0,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32681⟩, step32682⟩, step32683⟩, step32684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32685⟩, step32686⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
