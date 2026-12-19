import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32687 : Forces 14 118 11 [1,3,0,0,0,0,8,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step32688 : Forces 14 118 11 [1,3,10,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step61854 : Forces 14 118 12 [1,3,0,10,0,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61855 : Forces 14 118 12 [1,3,11,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107155 : Forces 14 118 13 [1,3,0,10,11,0,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107156 : Forces 14 118 13 [1,3,12,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step146627 : Forces 14 118 14 [1,3,0,10,11,12,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146628 : Forces 14 118 14 [1,3,13,10,11,12,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step176817 : Forces 14 118 16 [1,3,0,10,11,12,8,6,13,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176818 : Forces 14 118 16 [1,3,15,10,11,12,8,6,13,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step176819 : Forces 14 118 16 [1,3,0,10,11,12,8,6,13,9,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step166669 : Forces 14 118 15 [1,3,0,10,11,12,8,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step176817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146629 : Forces 14 118 14 [1,3,0,10,11,12,8,6,13,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166669
  decide +kernel

theorem step146630 : Forces 14 118 14 [1,3,0,10,11,12,8,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107157 : Forces 14 118 13 [1,3,0,10,11,12,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146629⟩, True.intro⟩, step146630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107158 : Forces 14 118 13 [1,3,0,10,11,0,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107159 : Forces 14 118 13 [1,3,0,10,11,0,8,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61856 : Forces 14 118 12 [1,3,0,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107156⟩, True.intro⟩, True.intro⟩, step107157⟩, True.intro⟩, True.intro⟩, step107158⟩, True.intro⟩, step107159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107160 : Forces 14 118 13 [1,3,0,10,0,11,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107161 : Forces 14 118 13 [1,3,12,10,0,11,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step146631 : Forces 14 118 14 [1,3,0,10,12,11,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146632 : Forces 14 118 14 [1,3,13,10,12,11,8,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step146633 : Forces 14 118 14 [1,3,0,10,12,11,8,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146634 : Forces 14 118 14 [1,3,0,10,12,11,8,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step107162 : Forces 14 118 13 [1,3,0,10,12,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146633⟩, True.intro⟩, step146634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146635 : Forces 14 118 14 [1,3,0,10,0,11,8,6,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146636 : Forces 14 118 14 [1,3,13,10,0,11,8,6,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step176820 : Forces 14 118 16 [1,3,0,10,13,11,8,6,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176821 : Forces 14 118 16 [1,3,15,10,13,11,8,6,12,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176822 : Forces 14 118 16 [1,3,0,10,13,11,8,6,12,9,15,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step166670 : Forces 14 118 15 [1,3,0,10,13,11,8,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146637 : Forces 14 118 14 [1,3,0,10,13,11,8,6,12,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166670
  decide +kernel

theorem step146638 : Forces 14 118 14 [1,3,0,10,0,11,8,6,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step107163 : Forces 14 118 13 [1,3,0,10,0,11,8,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step146635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146636⟩, True.intro⟩, step146637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107164 : Forces 14 118 13 [1,3,0,10,0,11,8,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61857 : Forces 14 118 12 [1,3,0,10,0,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107161⟩, True.intro⟩, step107162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107163⟩, True.intro⟩, step107164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107165 : Forces 14 118 13 [1,3,0,10,0,0,8,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107166 : Forces 14 118 13 [1,3,12,10,0,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146639 : Forces 14 118 14 [1,3,0,10,12,0,8,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146640 : Forces 14 118 14 [1,3,13,10,12,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step146641 : Forces 14 118 14 [1,3,0,10,12,13,8,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step146642 : Forces 14 118 14 [1,3,0,10,12,0,8,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107167 : Forces 14 118 13 [1,3,0,10,12,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step146639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146640⟩, True.intro⟩, True.intro⟩, step146641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107168 : Forces 14 118 13 [1,3,0,10,0,12,8,6,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107169 : Forces 14 118 13 [1,3,0,10,0,0,8,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61858 : Forces 14 118 12 [1,3,0,10,0,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step107165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107166⟩, True.intro⟩, step107167⟩, step107168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107170 : Forces 14 118 13 [1,3,0,10,0,0,8,6,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step107171 : Forces 14 118 13 [1,3,12,10,0,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146643 : Forces 14 118 14 [1,3,0,10,12,0,8,6,0,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146644 : Forces 14 118 14 [1,3,13,10,12,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146645 : Forces 14 118 14 [1,3,0,10,12,13,8,6,0,9,11,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step146646 : Forces 14 118 14 [1,3,0,10,12,0,8,6,13,9,11,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step107172 : Forces 14 118 13 [1,3,0,10,12,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step146643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146644⟩, True.intro⟩, True.intro⟩, step146645⟩, True.intro⟩, True.intro⟩, step146646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107173 : Forces 14 118 13 [1,3,0,10,0,12,8,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step107174 : Forces 14 118 13 [1,3,0,10,0,0,8,6,12,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61859 : Forces 14 118 12 [1,3,0,10,0,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step107170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107171⟩, True.intro⟩, step107172⟩, step107173⟩, True.intro⟩, True.intro⟩, step107174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32689 : Forces 14 118 11 [1,3,0,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61855⟩, True.intro⟩, step61856⟩, step61857⟩, True.intro⟩, True.intro⟩, step61858⟩, True.intro⟩, step61859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61860 : Forces 14 118 12 [1,3,0,0,10,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61861 : Forces 14 118 12 [1,3,11,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107175 : Forces 14 118 13 [1,3,0,11,10,0,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107176 : Forces 14 118 13 [1,3,12,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step146647 : Forces 14 118 14 [1,3,0,11,10,12,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146648 : Forces 14 118 14 [1,3,13,11,10,12,8,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step146649 : Forces 14 118 14 [1,3,0,11,10,12,8,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step146650 : Forces 14 118 14 [1,3,0,11,10,12,8,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107177 : Forces 14 118 13 [1,3,0,11,10,12,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146649⟩, True.intro⟩, step146650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107178 : Forces 14 118 13 [1,3,0,11,10,0,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107179 : Forces 14 118 13 [1,3,0,11,10,0,8,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61862 : Forces 14 118 12 [1,3,0,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107176⟩, True.intro⟩, True.intro⟩, step107177⟩, True.intro⟩, True.intro⟩, step107178⟩, True.intro⟩, step107179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107180 : Forces 14 118 13 [1,3,0,0,10,11,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146651 : Forces 14 118 14 [1,3,12,0,10,11,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146652 : Forces 14 118 14 [1,3,12,13,10,11,8,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146653 : Forces 14 118 14 [1,3,12,0,10,11,8,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146654 : Forces 14 118 14 [1,3,12,0,10,11,8,6,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step107181 : Forces 14 118 13 [1,3,12,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146653⟩, True.intro⟩, step146654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146655 : Forces 14 118 14 [1,3,0,12,10,11,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146656 : Forces 14 118 14 [1,3,13,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146657 : Forces 14 118 14 [1,3,0,12,10,11,8,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146658 : Forces 14 118 14 [1,3,0,12,10,11,8,6,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step107182 : Forces 14 118 13 [1,3,0,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146657⟩, True.intro⟩, step146658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107183 : Forces 14 118 13 [1,3,0,0,10,11,8,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107184 : Forces 14 118 13 [1,3,0,0,10,11,8,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61863 : Forces 14 118 12 [1,3,0,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107181⟩, step107182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107183⟩, True.intro⟩, step107184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107185 : Forces 14 118 13 [1,3,0,0,10,0,8,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step146659 : Forces 14 118 14 [1,3,12,0,10,0,8,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step146660 : Forces 14 118 14 [1,3,12,13,10,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step186565 : Forces 14 118 19 [1,3,12,0,10,13,8,6,11,9,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186566 : Forces 14 118 19 [1,3,12,18,10,13,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 10 34 ?_
  decide +kernel

theorem step186567 : Forces 14 118 19 [1,3,12,0,10,13,8,6,11,9,18,5,2] [] Required := by
  refine collision 6 9 10 13 25 ?_
  decide +kernel

theorem step185571 : Forces 14 118 18 [1,3,12,0,10,13,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step186565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182675 : Forces 14 118 17 [1,3,12,0,10,13,8,6,11,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step185571
  decide +kernel

theorem step176823 : Forces 14 118 16 [1,3,12,0,10,13,8,6,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182675
  decide +kernel

theorem step166671 : Forces 14 118 15 [1,3,12,0,10,13,8,6,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176823
  decide +kernel

theorem step146661 : Forces 14 118 14 [1,3,12,0,10,13,8,6,11,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166671
  decide +kernel

theorem step146662 : Forces 14 118 14 [1,3,12,0,10,0,8,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107186 : Forces 14 118 13 [1,3,12,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step146659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146660⟩, True.intro⟩, step146661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146663 : Forces 14 118 14 [1,3,0,12,10,0,8,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146664 : Forces 14 118 14 [1,3,13,12,10,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146665 : Forces 14 118 14 [1,3,0,12,10,13,8,6,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step146666 : Forces 14 118 14 [1,3,0,12,10,0,8,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107187 : Forces 14 118 13 [1,3,0,12,10,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step146663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146664⟩, True.intro⟩, True.intro⟩, step146665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107188 : Forces 14 118 13 [1,3,0,0,10,12,8,6,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107189 : Forces 14 118 13 [1,3,0,0,10,0,8,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61864 : Forces 14 118 12 [1,3,0,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step107185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107186⟩, step107187⟩, True.intro⟩, step107188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107190 : Forces 14 118 13 [1,3,0,0,10,0,8,6,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107191 : Forces 14 118 13 [1,3,12,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146667 : Forces 14 118 14 [1,3,0,12,10,0,8,6,0,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146668 : Forces 14 118 14 [1,3,13,12,10,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146669 : Forces 14 118 14 [1,3,0,12,10,13,8,6,0,9,11,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step146670 : Forces 14 118 14 [1,3,0,12,10,0,8,6,13,9,11,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step107192 : Forces 14 118 13 [1,3,0,12,10,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step146667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146668⟩, True.intro⟩, True.intro⟩, step146669⟩, True.intro⟩, True.intro⟩, step146670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107193 : Forces 14 118 13 [1,3,0,0,10,12,8,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step107194 : Forces 14 118 13 [1,3,0,0,10,0,8,6,12,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61865 : Forces 14 118 12 [1,3,0,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step107190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107191⟩, step107192⟩, True.intro⟩, step107193⟩, True.intro⟩, True.intro⟩, step107194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32690 : Forces 14 118 11 [1,3,0,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61861⟩, step61862⟩, True.intro⟩, step61863⟩, True.intro⟩, True.intro⟩, step61864⟩, True.intro⟩, step61865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61866 : Forces 14 118 12 [1,3,0,0,0,10,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step61867 : Forces 14 118 12 [1,3,11,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107195 : Forces 14 118 13 [1,3,0,11,0,10,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107196 : Forces 14 118 13 [1,3,12,11,0,10,8,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(238,p 0x1b356a2a525029271293111ca40a51852882942),(952,p 0x1b356a2a525025271e3148),(715,p 0x1b2d6a2a525025271e2948)] ?_
  decide +kernel

theorem step146671 : Forces 14 118 14 [1,3,0,11,12,10,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146672 : Forces 14 118 14 [1,3,13,11,12,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step146673 : Forces 14 118 14 [1,3,0,11,12,10,8,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step146674 : Forces 14 118 14 [1,3,0,11,12,10,8,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step107197 : Forces 14 118 13 [1,3,0,11,12,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146673⟩, True.intro⟩, step146674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107198 : Forces 14 118 13 [1,3,0,11,0,10,8,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146675 : Forces 14 118 14 [1,3,0,11,0,10,8,6,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146676 : Forces 14 118 14 [1,3,13,11,0,10,8,6,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146677 : Forces 14 118 14 [1,3,0,11,13,10,8,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step146678 : Forces 14 118 14 [1,3,0,11,0,10,8,6,13,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step107199 : Forces 14 118 13 [1,3,0,11,0,10,8,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step146675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146676⟩, True.intro⟩, step146677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61868 : Forces 14 118 12 [1,3,0,11,0,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107196⟩, True.intro⟩, step107197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107198⟩, True.intro⟩, step107199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107200 : Forces 14 118 13 [1,3,0,0,11,10,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146679 : Forces 14 118 14 [1,3,12,0,11,10,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146680 : Forces 14 118 14 [1,3,12,13,11,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step185572 : Forces 14 118 18 [1,3,12,0,11,10,8,6,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185573 : Forces 14 118 18 [1,3,12,17,11,10,8,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step185574 : Forces 14 118 18 [1,3,12,0,11,10,8,6,13,9,17,5,2] [] Required := by
  refine collision 5 8 10 13 24 ?_
  decide +kernel

theorem step182676 : Forces 14 118 17 [1,3,12,0,11,10,8,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176824 : Forces 14 118 16 [1,3,12,0,11,10,8,6,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182676
  decide +kernel

theorem step166672 : Forces 14 118 15 [1,3,12,0,11,10,8,6,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176824
  decide +kernel

theorem step146681 : Forces 14 118 14 [1,3,12,0,11,10,8,6,13,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166672
  decide +kernel

theorem step146682 : Forces 14 118 14 [1,3,12,0,11,10,8,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step107201 : Forces 14 118 13 [1,3,12,0,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146681⟩, True.intro⟩, step146682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146683 : Forces 14 118 14 [1,3,0,12,11,10,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146684 : Forces 14 118 14 [1,3,13,12,11,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step146685 : Forces 14 118 14 [1,3,0,12,11,10,8,6,13,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step146686 : Forces 14 118 14 [1,3,0,12,11,10,8,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step107202 : Forces 14 118 13 [1,3,0,12,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146685⟩, True.intro⟩, step146686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107203 : Forces 14 118 13 [1,3,0,0,11,10,8,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107204 : Forces 14 118 13 [1,3,0,0,11,10,8,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step61869 : Forces 14 118 12 [1,3,0,0,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step107200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107201⟩, step107202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107203⟩, True.intro⟩, step107204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61870 : Forces 14 118 12 [1,3,0,0,0,10,8,6,11,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444d24418820c2)] ?_
  decide +kernel

theorem step61871 : Forces 14 118 12 [1,3,0,0,0,10,8,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32691 : Forces 14 118 11 [1,3,0,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61867⟩, step61868⟩, step61869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61870⟩, True.intro⟩, step61871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61872 : Forces 14 118 12 [1,3,0,0,0,0,8,6,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61873 : Forces 14 118 12 [1,3,11,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107205 : Forces 14 118 13 [1,3,0,11,0,0,8,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107206 : Forces 14 118 13 [1,3,12,11,0,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146687 : Forces 14 118 14 [1,3,0,11,12,0,8,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146688 : Forces 14 118 14 [1,3,13,11,12,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146689 : Forces 14 118 14 [1,3,0,11,12,13,8,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146690 : Forces 14 118 14 [1,3,0,11,12,0,8,6,10,9,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107207 : Forces 14 118 13 [1,3,0,11,12,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146688⟩, True.intro⟩, True.intro⟩, step146689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146691 : Forces 14 118 14 [1,3,0,11,0,12,8,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146692 : Forces 14 118 14 [1,3,13,11,0,12,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146693 : Forces 14 118 14 [1,3,0,11,13,12,8,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146694 : Forces 14 118 14 [1,3,0,11,0,12,8,6,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107208 : Forces 14 118 13 [1,3,0,11,0,12,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146692⟩, True.intro⟩, step146693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107209 : Forces 14 118 13 [1,3,0,11,0,0,8,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61874 : Forces 14 118 12 [1,3,0,11,0,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step107205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107206⟩, True.intro⟩, step107207⟩, step107208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107210 : Forces 14 118 13 [1,3,0,0,11,0,8,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107211 : Forces 14 118 13 [1,3,12,0,11,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146695 : Forces 14 118 14 [1,3,0,12,11,0,8,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146696 : Forces 14 118 14 [1,3,13,12,11,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step146697 : Forces 14 118 14 [1,3,0,12,11,13,8,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146698 : Forces 14 118 14 [1,3,0,12,11,0,8,6,10,9,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107212 : Forces 14 118 13 [1,3,0,12,11,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146696⟩, True.intro⟩, True.intro⟩, step146697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107213 : Forces 14 118 13 [1,3,0,0,11,12,8,6,10,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step107214 : Forces 14 118 13 [1,3,0,0,11,0,8,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61875 : Forces 14 118 12 [1,3,0,0,11,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step107210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107211⟩, step107212⟩, True.intro⟩, step107213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61876 : Forces 14 118 12 [1,3,0,0,0,11,8,6,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61877 : Forces 14 118 12 [1,3,0,0,0,0,8,6,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32692 : Forces 14 118 11 [1,3,0,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step61872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61873⟩, step61874⟩, step61875⟩, step61876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61878 : Forces 14 118 12 [1,3,0,0,0,0,8,6,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d2814939344f34518828c2),(2,p 0x1529281293913cd24418820c2),(2,p 0x992940f3491c318818c2)] ?_
  decide +kernel

theorem step61879 : Forces 14 118 12 [1,3,11,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107215 : Forces 14 118 13 [1,3,0,11,0,0,8,6,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step107216 : Forces 14 118 13 [1,3,12,11,0,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146699 : Forces 14 118 14 [1,3,0,11,12,0,8,6,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146700 : Forces 14 118 14 [1,3,13,11,12,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182677 : Forces 14 118 17 [1,3,0,11,12,13,8,6,0,9,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step182678 : Forces 14 118 17 [1,3,16,11,12,13,8,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step182679 : Forces 14 118 17 [1,3,0,11,12,13,8,6,16,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step176825 : Forces 14 118 16 [1,3,0,11,12,13,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step182677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166673 : Forces 14 118 15 [1,3,0,11,12,13,8,6,0,9,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176825
  decide +kernel

theorem step146701 : Forces 14 118 14 [1,3,0,11,12,13,8,6,0,9,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166673
  decide +kernel

theorem step146702 : Forces 14 118 14 [1,3,0,11,12,0,8,6,13,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107217 : Forces 14 118 13 [1,3,0,11,12,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step146699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146700⟩, True.intro⟩, True.intro⟩, step146701⟩, True.intro⟩, True.intro⟩, step146702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107218 : Forces 14 118 13 [1,3,0,11,0,12,8,6,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step107219 : Forces 14 118 13 [1,3,0,11,0,0,8,6,12,9,10,5,2] [] Required := by
  refine collision 6 9 9 13 26 ?_
  decide +kernel

theorem step61880 : Forces 14 118 12 [1,3,0,11,0,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step107215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107216⟩, True.intro⟩, step107217⟩, step107218⟩, True.intro⟩, True.intro⟩, step107219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107220 : Forces 14 118 13 [1,3,0,0,11,0,8,6,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107221 : Forces 14 118 13 [1,3,12,0,11,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146703 : Forces 14 118 14 [1,3,0,12,11,0,8,6,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146704 : Forces 14 118 14 [1,3,13,12,11,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146705 : Forces 14 118 14 [1,3,0,12,11,13,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step146706 : Forces 14 118 14 [1,3,0,12,11,0,8,6,13,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107222 : Forces 14 118 13 [1,3,0,12,11,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step146703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146704⟩, True.intro⟩, True.intro⟩, step146705⟩, True.intro⟩, True.intro⟩, step146706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107223 : Forces 14 118 13 [1,3,0,0,11,12,8,6,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step107224 : Forces 14 118 13 [1,3,0,0,11,0,8,6,12,9,10,5,2] [] Required := by
  refine collision 6 9 9 13 26 ?_
  decide +kernel

theorem step61881 : Forces 14 118 12 [1,3,0,0,11,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step107220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107221⟩, step107222⟩, True.intro⟩, step107223⟩, True.intro⟩, True.intro⟩, step107224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61882 : Forces 14 118 12 [1,3,0,0,0,11,8,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step61883 : Forces 14 118 12 [1,3,0,0,0,0,8,6,11,9,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32693 : Forces 14 118 11 [1,3,0,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step61878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61879⟩, step61880⟩, step61881⟩, step61882⟩, True.intro⟩, True.intro⟩, step61883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17510 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32688⟩, step32689⟩, step32690⟩, step32691⟩, True.intro⟩, True.intro⟩, step32692⟩, True.intro⟩, step32693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17511 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step17512 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step17513 : Forces 14 118 10 [1,3,9,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1e6962108)] ?_
  decide +kernel

end Pure14L118
