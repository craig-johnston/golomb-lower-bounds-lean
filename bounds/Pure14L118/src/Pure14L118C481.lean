import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32533 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step32534 : Forces 14 118 11 [1,3,10,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step61308 : Forces 14 118 12 [1,3,0,8,10,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61309 : Forces 14 118 12 [1,3,11,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105961 : Forces 14 118 13 [1,3,0,8,10,11,9,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step105962 : Forces 14 118 13 [1,3,12,8,10,11,9,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105963 : Forces 14 118 13 [1,3,0,8,10,11,9,6,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145571 : Forces 14 118 14 [1,3,0,8,10,11,9,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145572 : Forces 14 118 14 [1,3,13,8,10,11,9,6,0,12,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step145573 : Forces 14 118 14 [1,3,0,8,10,11,9,6,13,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145574 : Forces 14 118 14 [1,3,0,8,10,11,9,6,0,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step105964 : Forces 14 118 13 [1,3,0,8,10,11,9,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step145571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145573⟩, True.intro⟩, step145574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145575 : Forces 14 118 14 [1,3,0,8,10,11,9,6,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145576 : Forces 14 118 14 [1,3,13,8,10,11,9,6,0,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145577 : Forces 14 118 14 [1,3,0,8,10,11,9,6,13,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step145578 : Forces 14 118 14 [1,3,0,8,10,11,9,6,0,13,12,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step105965 : Forces 14 118 13 [1,3,0,8,10,11,9,6,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step145575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145577⟩, step145578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61310 : Forces 14 118 12 [1,3,0,8,10,11,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step105961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105963⟩, step105964⟩, step105965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105966 : Forces 14 118 13 [1,3,0,8,10,0,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105967 : Forces 14 118 13 [1,3,12,8,10,0,9,6,11,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145579 : Forces 14 118 14 [1,3,0,8,10,12,9,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145580 : Forces 14 118 14 [1,3,13,8,10,12,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145581 : Forces 14 118 14 [1,3,0,8,10,12,9,6,11,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145582 : Forces 14 118 14 [1,3,0,8,10,12,9,6,11,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step105968 : Forces 14 118 13 [1,3,0,8,10,12,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step145579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145581⟩, step145582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145583 : Forces 14 118 14 [1,3,0,8,10,0,9,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145584 : Forces 14 118 14 [1,3,13,8,10,0,9,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145585 : Forces 14 118 14 [1,3,0,8,10,13,9,6,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step145586 : Forces 14 118 14 [1,3,0,8,10,0,9,6,11,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step105969 : Forces 14 118 13 [1,3,0,8,10,0,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step145583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145584⟩, True.intro⟩, True.intro⟩, step145585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105970 : Forces 14 118 13 [1,3,0,8,10,0,9,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61311 : Forces 14 118 12 [1,3,0,8,10,0,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step105966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105967⟩, True.intro⟩, True.intro⟩, step105968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105969⟩, step105970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105971 : Forces 14 118 13 [1,3,0,8,10,0,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105972 : Forces 14 118 13 [1,3,12,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145587 : Forces 14 118 14 [1,3,0,8,10,12,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145588 : Forces 14 118 14 [1,3,13,8,10,12,9,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step145589 : Forces 14 118 14 [1,3,0,8,10,12,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145590 : Forces 14 118 14 [1,3,0,8,10,12,9,6,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step105973 : Forces 14 118 13 [1,3,0,8,10,12,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145589⟩, True.intro⟩, step145590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105974 : Forces 14 118 13 [1,3,0,8,10,0,9,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145591 : Forces 14 118 14 [1,3,0,8,10,0,9,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145592 : Forces 14 118 14 [1,3,13,8,10,0,9,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145593 : Forces 14 118 14 [1,3,0,8,10,13,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step145594 : Forces 14 118 14 [1,3,0,8,10,0,9,6,13,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step105975 : Forces 14 118 13 [1,3,0,8,10,0,9,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step145591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145592⟩, True.intro⟩, True.intro⟩, step145593⟩, True.intro⟩, True.intro⟩, step145594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61312 : Forces 14 118 12 [1,3,0,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105972⟩, True.intro⟩, True.intro⟩, step105973⟩, True.intro⟩, True.intro⟩, step105974⟩, True.intro⟩, step105975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61313 : Forces 14 118 12 [1,3,0,8,10,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32535 : Forces 14 118 11 [1,3,0,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61309⟩, True.intro⟩, True.intro⟩, step61310⟩, True.intro⟩, True.intro⟩, step61311⟩, step61312⟩, step61313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61314 : Forces 14 118 12 [1,3,0,8,0,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61315 : Forces 14 118 12 [1,3,11,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step61316 : Forces 14 118 12 [1,3,0,8,11,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step105976 : Forces 14 118 13 [1,3,0,8,0,10,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105977 : Forces 14 118 13 [1,3,12,8,0,10,9,6,11,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145595 : Forces 14 118 14 [1,3,0,8,12,10,9,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145596 : Forces 14 118 14 [1,3,13,8,12,10,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145597 : Forces 14 118 14 [1,3,0,8,12,10,9,6,11,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145598 : Forces 14 118 14 [1,3,0,8,12,10,9,6,11,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105978 : Forces 14 118 13 [1,3,0,8,12,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step145595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145597⟩, step145598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145599 : Forces 14 118 14 [1,3,0,8,0,10,9,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145600 : Forces 14 118 14 [1,3,13,8,0,10,9,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145601 : Forces 14 118 14 [1,3,0,8,13,10,9,6,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step145602 : Forces 14 118 14 [1,3,0,8,0,10,9,6,11,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step105979 : Forces 14 118 13 [1,3,0,8,0,10,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step145599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145600⟩, True.intro⟩, step145601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105980 : Forces 14 118 13 [1,3,0,8,0,10,9,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61317 : Forces 14 118 12 [1,3,0,8,0,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step105976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105977⟩, True.intro⟩, step105978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105979⟩, step105980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105981 : Forces 14 118 13 [1,3,0,8,0,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105982 : Forces 14 118 13 [1,3,12,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145603 : Forces 14 118 14 [1,3,0,8,12,10,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145604 : Forces 14 118 14 [1,3,13,8,12,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step145605 : Forces 14 118 14 [1,3,0,8,12,10,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145606 : Forces 14 118 14 [1,3,0,8,12,10,9,6,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105983 : Forces 14 118 13 [1,3,0,8,12,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145605⟩, True.intro⟩, step145606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145607 : Forces 14 118 14 [1,3,0,8,0,10,9,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145608 : Forces 14 118 14 [1,3,13,8,0,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step145609 : Forces 14 118 14 [1,3,0,8,13,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step145610 : Forces 14 118 14 [1,3,0,8,0,10,9,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105984 : Forces 14 118 13 [1,3,0,8,0,10,9,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step145607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145608⟩, True.intro⟩, step145609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105985 : Forces 14 118 13 [1,3,0,8,0,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61318 : Forces 14 118 12 [1,3,0,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105982⟩, True.intro⟩, step105983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105984⟩, True.intro⟩, step105985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105986 : Forces 14 118 13 [1,3,0,8,0,10,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105987 : Forces 14 118 13 [1,3,12,8,0,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145611 : Forces 14 118 14 [1,3,0,8,12,10,9,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145612 : Forces 14 118 14 [1,3,13,8,12,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145613 : Forces 14 118 14 [1,3,0,8,12,10,9,6,13,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145614 : Forces 14 118 14 [1,3,0,8,12,10,9,6,0,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step105988 : Forces 14 118 13 [1,3,0,8,12,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step145611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145613⟩, step145614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105989 : Forces 14 118 13 [1,3,0,8,0,10,9,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step145615 : Forces 14 118 14 [1,3,0,8,0,10,9,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step145616 : Forces 14 118 14 [1,3,13,8,0,10,9,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145617 : Forces 14 118 14 [1,3,0,8,13,10,9,6,0,12,11,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step145618 : Forces 14 118 14 [1,3,0,8,0,10,9,6,13,12,11,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step105990 : Forces 14 118 13 [1,3,0,8,0,10,9,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step145615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145616⟩, True.intro⟩, step145617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61319 : Forces 14 118 12 [1,3,0,8,0,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step105986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105987⟩, True.intro⟩, step105988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105989⟩, step105990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32536 : Forces 14 118 11 [1,3,0,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61315⟩, True.intro⟩, step61316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61317⟩, step61318⟩, step61319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61320 : Forces 14 118 12 [1,3,0,8,0,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61321 : Forces 14 118 12 [1,3,11,8,0,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105991 : Forces 14 118 13 [1,3,0,8,11,0,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105992 : Forces 14 118 13 [1,3,12,8,11,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step145619 : Forces 14 118 14 [1,3,0,8,11,12,9,6,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145620 : Forces 14 118 14 [1,3,13,8,11,12,9,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145621 : Forces 14 118 14 [1,3,0,8,11,12,9,6,10,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step166567 : Forces 14 118 15 [1,3,0,8,11,12,9,6,10,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166568 : Forces 14 118 15 [1,3,14,8,11,12,9,6,10,0,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166569 : Forces 14 118 15 [1,3,0,8,11,12,9,6,10,14,13,5,2] [] Required := by
  refine collision 4 7 9 12 32 ?_
  decide +kernel

theorem step145622 : Forces 14 118 14 [1,3,0,8,11,12,9,6,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step166567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105993 : Forces 14 118 13 [1,3,0,8,11,12,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step145619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145621⟩, step145622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145623 : Forces 14 118 14 [1,3,0,8,11,0,9,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145624 : Forces 14 118 14 [1,3,13,8,11,0,9,6,10,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145625 : Forces 14 118 14 [1,3,0,8,11,13,9,6,10,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145626 : Forces 14 118 14 [1,3,0,8,11,0,9,6,10,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step105994 : Forces 14 118 13 [1,3,0,8,11,0,9,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step145623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145624⟩, True.intro⟩, True.intro⟩, step145625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105995 : Forces 14 118 13 [1,3,0,8,11,0,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61322 : Forces 14 118 12 [1,3,0,8,11,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step105991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105992⟩, True.intro⟩, True.intro⟩, step105993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105994⟩, step105995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105996 : Forces 14 118 13 [1,3,0,8,0,11,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105997 : Forces 14 118 13 [1,3,12,8,0,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105998 : Forces 14 118 13 [1,3,0,8,12,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step145627 : Forces 14 118 14 [1,3,0,8,0,11,9,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145628 : Forces 14 118 14 [1,3,13,8,0,11,9,6,10,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145629 : Forces 14 118 14 [1,3,0,8,13,11,9,6,10,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145630 : Forces 14 118 14 [1,3,0,8,0,11,9,6,10,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step105999 : Forces 14 118 13 [1,3,0,8,0,11,9,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step145627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145628⟩, True.intro⟩, step145629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145631 : Forces 14 118 14 [1,3,0,8,0,11,9,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145632 : Forces 14 118 14 [1,3,13,8,0,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166570 : Forces 14 118 15 [1,3,0,8,13,11,9,6,10,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166571 : Forces 14 118 15 [1,3,14,8,13,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166572 : Forces 14 118 15 [1,3,0,8,13,11,9,6,10,14,12,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step145633 : Forces 14 118 14 [1,3,0,8,13,11,9,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step166570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145634 : Forces 14 118 14 [1,3,0,8,0,11,9,6,10,13,12,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106000 : Forces 14 118 13 [1,3,0,8,0,11,9,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step145631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145632⟩, True.intro⟩, step145633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61323 : Forces 14 118 12 [1,3,0,8,0,11,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step105996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105997⟩, True.intro⟩, step105998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105999⟩, step106000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106001 : Forces 14 118 13 [1,3,0,8,0,0,9,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106002 : Forces 14 118 13 [1,3,12,8,0,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step145635 : Forces 14 118 14 [1,3,0,8,12,0,9,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145636 : Forces 14 118 14 [1,3,13,8,12,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step145637 : Forces 14 118 14 [1,3,0,8,12,13,9,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step145638 : Forces 14 118 14 [1,3,0,8,12,0,9,6,10,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106003 : Forces 14 118 13 [1,3,0,8,12,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step145635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145636⟩, True.intro⟩, True.intro⟩, step145637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106004 : Forces 14 118 13 [1,3,0,8,0,12,9,6,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106005 : Forces 14 118 13 [1,3,0,8,0,0,9,6,10,11,12,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step61324 : Forces 14 118 12 [1,3,0,8,0,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106002⟩, True.intro⟩, step106003⟩, step106004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61325 : Forces 14 118 12 [1,3,0,8,0,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32537 : Forces 14 118 11 [1,3,0,8,0,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61321⟩, True.intro⟩, step61322⟩, step61323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61324⟩, step61325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61326 : Forces 14 118 12 [1,3,0,8,0,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61327 : Forces 14 118 12 [1,3,11,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106006 : Forces 14 118 13 [1,3,0,8,11,0,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106007 : Forces 14 118 13 [1,3,12,8,11,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145639 : Forces 14 118 14 [1,3,0,8,11,12,9,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145640 : Forces 14 118 14 [1,3,13,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step145641 : Forces 14 118 14 [1,3,0,8,11,12,9,6,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step145642 : Forces 14 118 14 [1,3,0,8,11,12,9,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step106008 : Forces 14 118 13 [1,3,0,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145641⟩, True.intro⟩, step145642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145643 : Forces 14 118 14 [1,3,0,8,11,0,9,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145644 : Forces 14 118 14 [1,3,13,8,11,0,9,6,12,10,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a45ad04c83143988),(1,p 0x6cd5a85ad24c83143188)] ?_
  decide +kernel

theorem step145645 : Forces 14 118 14 [1,3,0,8,11,13,9,6,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145646 : Forces 14 118 14 [1,3,0,8,11,0,9,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106009 : Forces 14 118 13 [1,3,0,8,11,0,9,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step145643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145644⟩, True.intro⟩, True.intro⟩, step145645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106010 : Forces 14 118 13 [1,3,0,8,11,0,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61328 : Forces 14 118 12 [1,3,0,8,11,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106007⟩, True.intro⟩, True.intro⟩, step106008⟩, True.intro⟩, True.intro⟩, step106009⟩, True.intro⟩, step106010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106011 : Forces 14 118 13 [1,3,0,8,0,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106012 : Forces 14 118 13 [1,3,12,8,0,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106013 : Forces 14 118 13 [1,3,0,8,12,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step145647 : Forces 14 118 14 [1,3,0,8,0,11,9,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145648 : Forces 14 118 14 [1,3,13,8,0,11,9,6,12,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step166573 : Forces 14 118 15 [1,3,0,8,13,11,9,6,12,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166574 : Forces 14 118 15 [1,3,14,8,13,11,9,6,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step166575 : Forces 14 118 15 [1,3,0,8,13,11,9,6,12,10,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step145649 : Forces 14 118 14 [1,3,0,8,13,11,9,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step166573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145650 : Forces 14 118 14 [1,3,0,8,0,11,9,6,12,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106014 : Forces 14 118 13 [1,3,0,8,0,11,9,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step145647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145648⟩, True.intro⟩, step145649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145651 : Forces 14 118 14 [1,3,0,8,0,11,9,6,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step145652 : Forces 14 118 14 [1,3,13,8,0,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166576 : Forces 14 118 15 [1,3,0,8,13,11,9,6,0,10,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166577 : Forces 14 118 15 [1,3,14,8,13,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166578 : Forces 14 118 15 [1,3,0,8,13,11,9,6,14,10,12,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step145653 : Forces 14 118 14 [1,3,0,8,13,11,9,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step166576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145654 : Forces 14 118 14 [1,3,0,8,0,11,9,6,13,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106015 : Forces 14 118 13 [1,3,0,8,0,11,9,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step145651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145652⟩, True.intro⟩, step145653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61329 : Forces 14 118 12 [1,3,0,8,0,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106012⟩, True.intro⟩, step106013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106014⟩, True.intro⟩, step106015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106016 : Forces 14 118 13 [1,3,0,8,0,0,9,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106017 : Forces 14 118 13 [1,3,12,8,0,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145655 : Forces 14 118 14 [1,3,0,8,12,0,9,6,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145656 : Forces 14 118 14 [1,3,13,8,12,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step166579 : Forces 14 118 15 [1,3,0,8,12,13,9,6,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166580 : Forces 14 118 15 [1,3,14,8,12,13,9,6,11,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166581 : Forces 14 118 15 [1,3,0,8,12,13,9,6,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step145657 : Forces 14 118 14 [1,3,0,8,12,13,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step166579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145658 : Forces 14 118 14 [1,3,0,8,12,0,9,6,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106018 : Forces 14 118 13 [1,3,0,8,12,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step145655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145656⟩, True.intro⟩, True.intro⟩, step145657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106019 : Forces 14 118 13 [1,3,0,8,0,12,9,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106020 : Forces 14 118 13 [1,3,0,8,0,0,9,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61330 : Forces 14 118 12 [1,3,0,8,0,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step106016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106017⟩, True.intro⟩, step106018⟩, step106019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106021 : Forces 14 118 13 [1,3,0,8,0,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step106022 : Forces 14 118 13 [1,3,12,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145659 : Forces 14 118 14 [1,3,0,8,12,0,9,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145660 : Forces 14 118 14 [1,3,13,8,12,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145661 : Forces 14 118 14 [1,3,0,8,12,13,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step145662 : Forces 14 118 14 [1,3,0,8,12,0,9,6,13,10,11,5,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step106023 : Forces 14 118 13 [1,3,0,8,12,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step145659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145660⟩, True.intro⟩, True.intro⟩, step145661⟩, True.intro⟩, True.intro⟩, step145662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106024 : Forces 14 118 13 [1,3,0,8,0,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step106025 : Forces 14 118 13 [1,3,0,8,0,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61331 : Forces 14 118 12 [1,3,0,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106022⟩, True.intro⟩, step106023⟩, step106024⟩, True.intro⟩, True.intro⟩, step106025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32538 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61327⟩, True.intro⟩, step61328⟩, step61329⟩, True.intro⟩, True.intro⟩, step61330⟩, True.intro⟩, step61331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32539 : Forces 14 118 11 [1,3,0,8,0,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17484 : Forces 14 118 10 [1,3,0,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32534⟩, True.intro⟩, step32535⟩, step32536⟩, True.intro⟩, True.intro⟩, step32537⟩, step32538⟩, step32539⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
