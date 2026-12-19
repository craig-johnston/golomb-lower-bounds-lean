import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32757 : Forces 14 118 11 [1,3,0,0,0,0,9,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step32758 : Forces 14 118 11 [1,3,10,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58841842082102),(1666,p 0x94a46962108)] ?_
  decide +kernel

theorem step62118 : Forces 14 118 12 [1,3,0,10,0,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step62119 : Forces 14 118 12 [1,3,11,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107727 : Forces 14 118 13 [1,3,0,10,11,0,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107728 : Forces 14 118 13 [1,3,12,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step107729 : Forces 14 118 13 [1,3,0,10,11,12,9,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147172 : Forces 14 118 14 [1,3,0,10,11,0,9,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147173 : Forces 14 118 14 [1,3,13,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step166724 : Forces 14 118 15 [1,3,0,10,11,13,9,6,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166725 : Forces 14 118 15 [1,3,14,10,11,13,9,6,12,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166726 : Forces 14 118 15 [1,3,0,10,11,13,9,6,12,8,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step147174 : Forces 14 118 14 [1,3,0,10,11,13,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147175 : Forces 14 118 14 [1,3,0,10,11,0,9,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107730 : Forces 14 118 13 [1,3,0,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147173⟩, True.intro⟩, True.intro⟩, step147174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147176 : Forces 14 118 14 [1,3,0,10,11,0,9,6,0,8,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147177 : Forces 14 118 14 [1,3,13,10,11,0,9,6,0,8,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166727 : Forces 14 118 15 [1,3,0,10,11,13,9,6,0,8,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166728 : Forces 14 118 15 [1,3,14,10,11,13,9,6,0,8,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166729 : Forces 14 118 15 [1,3,0,10,11,13,9,6,14,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147178 : Forces 14 118 14 [1,3,0,10,11,13,9,6,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step166727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147179 : Forces 14 118 14 [1,3,0,10,11,0,9,6,13,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step107731 : Forces 14 118 13 [1,3,0,10,11,0,9,6,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step147176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147177⟩, True.intro⟩, True.intro⟩, step147178⟩, True.intro⟩, True.intro⟩, step147179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62120 : Forces 14 118 12 [1,3,0,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107728⟩, True.intro⟩, True.intro⟩, step107729⟩, True.intro⟩, True.intro⟩, step107730⟩, True.intro⟩, step107731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107732 : Forces 14 118 13 [1,3,0,10,0,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107733 : Forces 14 118 13 [1,3,12,10,0,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147180 : Forces 14 118 14 [1,3,0,10,12,11,9,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147181 : Forces 14 118 14 [1,3,13,10,12,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step166730 : Forces 14 118 15 [1,3,0,10,12,11,9,6,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166731 : Forces 14 118 15 [1,3,14,10,12,11,9,6,13,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step166732 : Forces 14 118 15 [1,3,0,10,12,11,9,6,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step147182 : Forces 14 118 14 [1,3,0,10,12,11,9,6,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step166730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147183 : Forces 14 118 14 [1,3,0,10,12,11,9,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107734 : Forces 14 118 13 [1,3,0,10,12,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147182⟩, True.intro⟩, step147183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107735 : Forces 14 118 13 [1,3,0,10,0,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107736 : Forces 14 118 13 [1,3,0,10,0,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62121 : Forces 14 118 12 [1,3,0,10,0,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107733⟩, True.intro⟩, step107734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107735⟩, True.intro⟩, step107736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107737 : Forces 14 118 13 [1,3,0,10,0,0,9,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107738 : Forces 14 118 13 [1,3,12,10,0,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step147184 : Forces 14 118 14 [1,3,0,10,12,0,9,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147185 : Forces 14 118 14 [1,3,13,10,12,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147186 : Forces 14 118 14 [1,3,0,10,12,13,9,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step147187 : Forces 14 118 14 [1,3,0,10,12,0,9,6,11,8,13,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step107739 : Forces 14 118 13 [1,3,0,10,12,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147185⟩, True.intro⟩, True.intro⟩, step147186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147188 : Forces 14 118 14 [1,3,0,10,0,12,9,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147189 : Forces 14 118 14 [1,3,13,10,0,12,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147190 : Forces 14 118 14 [1,3,0,10,13,12,9,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step147191 : Forces 14 118 14 [1,3,0,10,0,12,9,6,11,8,13,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step107740 : Forces 14 118 13 [1,3,0,10,0,12,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147189⟩, True.intro⟩, step147190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107741 : Forces 14 118 13 [1,3,0,10,0,0,9,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62122 : Forces 14 118 12 [1,3,0,10,0,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107738⟩, True.intro⟩, step107739⟩, step107740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107742 : Forces 14 118 13 [1,3,0,10,0,0,9,6,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step107743 : Forces 14 118 13 [1,3,12,10,0,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147192 : Forces 14 118 14 [1,3,0,10,12,0,9,6,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147193 : Forces 14 118 14 [1,3,13,10,12,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147194 : Forces 14 118 14 [1,3,0,10,12,13,9,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step147195 : Forces 14 118 14 [1,3,0,10,12,0,9,6,13,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107744 : Forces 14 118 13 [1,3,0,10,12,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step147192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147193⟩, True.intro⟩, True.intro⟩, step147194⟩, True.intro⟩, True.intro⟩, step147195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107745 : Forces 14 118 13 [1,3,0,10,0,12,9,6,0,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step107746 : Forces 14 118 13 [1,3,0,10,0,0,9,6,12,8,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step62123 : Forces 14 118 12 [1,3,0,10,0,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step107742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107743⟩, True.intro⟩, step107744⟩, step107745⟩, True.intro⟩, True.intro⟩, step107746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32759 : Forces 14 118 11 [1,3,0,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62119⟩, True.intro⟩, step62120⟩, step62121⟩, True.intro⟩, True.intro⟩, step62122⟩, True.intro⟩, step62123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62124 : Forces 14 118 12 [1,3,0,0,10,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step62125 : Forces 14 118 12 [1,3,11,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107747 : Forces 14 118 13 [1,3,0,11,10,0,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107748 : Forces 14 118 13 [1,3,12,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step107749 : Forces 14 118 13 [1,3,0,11,10,12,9,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147196 : Forces 14 118 14 [1,3,0,11,10,0,9,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147197 : Forces 14 118 14 [1,3,13,11,10,0,9,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step147198 : Forces 14 118 14 [1,3,0,11,10,13,9,6,12,8,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step147199 : Forces 14 118 14 [1,3,0,11,10,0,9,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107750 : Forces 14 118 13 [1,3,0,11,10,0,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147197⟩, True.intro⟩, True.intro⟩, step147198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147200 : Forces 14 118 14 [1,3,0,11,10,0,9,6,0,8,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147201 : Forces 14 118 14 [1,3,13,11,10,0,9,6,0,8,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166733 : Forces 14 118 15 [1,3,0,11,10,13,9,6,0,8,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166734 : Forces 14 118 15 [1,3,14,11,10,13,9,6,0,8,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166735 : Forces 14 118 15 [1,3,0,11,10,13,9,6,14,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147202 : Forces 14 118 14 [1,3,0,11,10,13,9,6,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step166733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147203 : Forces 14 118 14 [1,3,0,11,10,0,9,6,13,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step107751 : Forces 14 118 13 [1,3,0,11,10,0,9,6,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step147200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147201⟩, True.intro⟩, True.intro⟩, step147202⟩, True.intro⟩, True.intro⟩, step147203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62126 : Forces 14 118 12 [1,3,0,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107748⟩, True.intro⟩, True.intro⟩, step107749⟩, True.intro⟩, True.intro⟩, step107750⟩, True.intro⟩, step107751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107752 : Forces 14 118 13 [1,3,0,0,10,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step107753 : Forces 14 118 13 [1,3,12,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147204 : Forces 14 118 14 [1,3,0,12,10,11,9,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147205 : Forces 14 118 14 [1,3,13,12,10,11,9,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step147206 : Forces 14 118 14 [1,3,0,12,10,11,9,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147207 : Forces 14 118 14 [1,3,0,12,10,11,9,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107754 : Forces 14 118 13 [1,3,0,12,10,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147206⟩, True.intro⟩, step147207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107755 : Forces 14 118 13 [1,3,0,0,10,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107756 : Forces 14 118 13 [1,3,0,0,10,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62127 : Forces 14 118 12 [1,3,0,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107753⟩, step107754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107755⟩, True.intro⟩, step107756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107757 : Forces 14 118 13 [1,3,0,0,10,0,9,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107758 : Forces 14 118 13 [1,3,12,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147208 : Forces 14 118 14 [1,3,0,12,10,0,9,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147209 : Forces 14 118 14 [1,3,13,12,10,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step147210 : Forces 14 118 14 [1,3,0,12,10,13,9,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step147211 : Forces 14 118 14 [1,3,0,12,10,0,9,6,11,8,13,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step107759 : Forces 14 118 13 [1,3,0,12,10,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147209⟩, True.intro⟩, True.intro⟩, step147210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147212 : Forces 14 118 14 [1,3,0,0,10,12,9,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step147213 : Forces 14 118 14 [1,3,13,0,10,12,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147214 : Forces 14 118 14 [1,3,0,13,10,12,9,6,11,8,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step147215 : Forces 14 118 14 [1,3,0,0,10,12,9,6,11,8,13,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step107760 : Forces 14 118 13 [1,3,0,0,10,12,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147213⟩, step147214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107761 : Forces 14 118 13 [1,3,0,0,10,0,9,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62128 : Forces 14 118 12 [1,3,0,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107758⟩, step107759⟩, True.intro⟩, step107760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107762 : Forces 14 118 13 [1,3,0,0,10,0,9,6,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107763 : Forces 14 118 13 [1,3,12,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147216 : Forces 14 118 14 [1,3,0,12,10,0,9,6,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147217 : Forces 14 118 14 [1,3,13,12,10,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147218 : Forces 14 118 14 [1,3,0,12,10,13,9,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step147219 : Forces 14 118 14 [1,3,0,12,10,0,9,6,13,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107764 : Forces 14 118 13 [1,3,0,12,10,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step147216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147217⟩, True.intro⟩, True.intro⟩, step147218⟩, True.intro⟩, True.intro⟩, step147219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107765 : Forces 14 118 13 [1,3,0,0,10,12,9,6,0,8,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step107766 : Forces 14 118 13 [1,3,0,0,10,0,9,6,12,8,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step62129 : Forces 14 118 12 [1,3,0,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step107762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107763⟩, step107764⟩, True.intro⟩, step107765⟩, True.intro⟩, True.intro⟩, step107766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32760 : Forces 14 118 11 [1,3,0,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62125⟩, step62126⟩, True.intro⟩, step62127⟩, True.intro⟩, True.intro⟩, step62128⟩, True.intro⟩, step62129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62130 : Forces 14 118 12 [1,3,0,0,0,10,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step62131 : Forces 14 118 12 [1,3,11,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107767 : Forces 14 118 13 [1,3,0,11,0,10,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107768 : Forces 14 118 13 [1,3,12,11,0,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147220 : Forces 14 118 14 [1,3,0,11,12,10,9,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147221 : Forces 14 118 14 [1,3,13,11,12,10,9,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step147222 : Forces 14 118 14 [1,3,0,11,12,10,9,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step166736 : Forces 14 118 15 [1,3,0,11,12,10,9,6,0,8,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166737 : Forces 14 118 15 [1,3,14,11,12,10,9,6,0,8,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166738 : Forces 14 118 15 [1,3,0,11,12,10,9,6,14,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step147223 : Forces 14 118 14 [1,3,0,11,12,10,9,6,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step166736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107769 : Forces 14 118 13 [1,3,0,11,12,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147222⟩, True.intro⟩, step147223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147224 : Forces 14 118 14 [1,3,0,11,0,10,9,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147225 : Forces 14 118 14 [1,3,13,11,0,10,9,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step166739 : Forces 14 118 15 [1,3,0,11,13,10,9,6,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166740 : Forces 14 118 15 [1,3,14,11,13,10,9,6,12,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166741 : Forces 14 118 15 [1,3,0,11,13,10,9,6,12,8,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step147226 : Forces 14 118 14 [1,3,0,11,13,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147227 : Forces 14 118 14 [1,3,0,11,0,10,9,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107770 : Forces 14 118 13 [1,3,0,11,0,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147225⟩, True.intro⟩, step147226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107771 : Forces 14 118 13 [1,3,0,11,0,10,9,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62132 : Forces 14 118 12 [1,3,0,11,0,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107768⟩, True.intro⟩, step107769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107770⟩, True.intro⟩, step107771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107772 : Forces 14 118 13 [1,3,0,0,11,10,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step107773 : Forces 14 118 13 [1,3,12,0,11,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step147228 : Forces 14 118 14 [1,3,0,12,11,10,9,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147229 : Forces 14 118 14 [1,3,13,12,11,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step147230 : Forces 14 118 14 [1,3,0,12,11,10,9,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147231 : Forces 14 118 14 [1,3,0,12,11,10,9,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step107774 : Forces 14 118 13 [1,3,0,12,11,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147230⟩, True.intro⟩, step147231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147232 : Forces 14 118 14 [1,3,0,0,11,10,9,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step166742 : Forces 14 118 15 [1,3,13,0,11,10,9,6,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166743 : Forces 14 118 15 [1,3,13,14,11,10,9,6,12,8,0,5,2] [] Required := by
  refine collision 3 6 6 10 35 ?_
  decide +kernel

theorem step166744 : Forces 14 118 15 [1,3,13,0,11,10,9,6,12,8,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step147233 : Forces 14 118 14 [1,3,13,0,11,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147234 : Forces 14 118 14 [1,3,0,13,11,10,9,6,12,8,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step147235 : Forces 14 118 14 [1,3,0,0,11,10,9,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107775 : Forces 14 118 13 [1,3,0,0,11,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147233⟩, step147234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107776 : Forces 14 118 13 [1,3,0,0,11,10,9,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62133 : Forces 14 118 12 [1,3,0,0,11,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107773⟩, step107774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107775⟩, True.intro⟩, step107776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62134 : Forces 14 118 12 [1,3,0,0,0,10,9,6,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62135 : Forces 14 118 12 [1,3,0,0,0,10,9,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step32761 : Forces 14 118 11 [1,3,0,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62131⟩, step62132⟩, step62133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62134⟩, True.intro⟩, step62135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62136 : Forces 14 118 12 [1,3,0,0,0,0,9,6,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step62137 : Forces 14 118 12 [1,3,11,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107777 : Forces 14 118 13 [1,3,0,11,0,0,9,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107778 : Forces 14 118 13 [1,3,12,11,0,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147236 : Forces 14 118 14 [1,3,0,11,12,0,9,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147237 : Forces 14 118 14 [1,3,13,11,12,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step147238 : Forces 14 118 14 [1,3,0,11,12,13,9,6,10,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147239 : Forces 14 118 14 [1,3,0,11,12,0,9,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107779 : Forces 14 118 13 [1,3,0,11,12,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147237⟩, True.intro⟩, True.intro⟩, step147238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147240 : Forces 14 118 14 [1,3,0,11,0,12,9,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147241 : Forces 14 118 14 [1,3,13,11,0,12,9,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step147242 : Forces 14 118 14 [1,3,0,11,13,12,9,6,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step147243 : Forces 14 118 14 [1,3,0,11,0,12,9,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107780 : Forces 14 118 13 [1,3,0,11,0,12,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147241⟩, True.intro⟩, step147242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107781 : Forces 14 118 13 [1,3,0,11,0,0,9,6,10,8,12,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step62138 : Forces 14 118 12 [1,3,0,11,0,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107778⟩, True.intro⟩, step107779⟩, step107780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107782 : Forces 14 118 13 [1,3,0,0,11,0,9,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107783 : Forces 14 118 13 [1,3,12,0,11,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147244 : Forces 14 118 14 [1,3,0,12,11,0,9,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147245 : Forces 14 118 14 [1,3,13,12,11,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147246 : Forces 14 118 14 [1,3,0,12,11,13,9,6,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step147247 : Forces 14 118 14 [1,3,0,12,11,0,9,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107784 : Forces 14 118 13 [1,3,0,12,11,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147245⟩, True.intro⟩, True.intro⟩, step147246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107785 : Forces 14 118 13 [1,3,0,0,11,12,9,6,10,8,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step107786 : Forces 14 118 13 [1,3,0,0,11,0,9,6,10,8,12,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step62139 : Forces 14 118 12 [1,3,0,0,11,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107783⟩, step107784⟩, True.intro⟩, step107785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107787 : Forces 14 118 13 [1,3,0,0,0,11,9,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step107788 : Forces 14 118 13 [1,3,12,0,0,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147248 : Forces 14 118 14 [1,3,0,12,0,11,9,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147249 : Forces 14 118 14 [1,3,13,12,0,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147250 : Forces 14 118 14 [1,3,0,12,13,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step147251 : Forces 14 118 14 [1,3,0,12,0,11,9,6,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107789 : Forces 14 118 13 [1,3,0,12,0,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147249⟩, True.intro⟩, step147250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107790 : Forces 14 118 13 [1,3,0,0,12,11,9,6,10,8,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step107791 : Forces 14 118 13 [1,3,0,0,0,11,9,6,10,8,12,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step62140 : Forces 14 118 12 [1,3,0,0,0,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107788⟩, step107789⟩, step107790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62141 : Forces 14 118 12 [1,3,0,0,0,0,9,6,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32762 : Forces 14 118 11 [1,3,0,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step62136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62137⟩, step62138⟩, step62139⟩, step62140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32763 : Forces 14 118 11 [1,3,0,0,0,0,9,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17525 : Forces 14 118 10 [1,3,0,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32758⟩, step32759⟩, step32760⟩, step32761⟩, True.intro⟩, True.intro⟩, step32762⟩, True.intro⟩, step32763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32764 : Forces 14 118 11 [1,3,0,0,0,0,0,6,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad055344f34518828c2),(2,p 0x366ad44d13cd24418820c2),(2,p 0x6ad644f3491c318818c2)] ?_
  decide +kernel

theorem step32765 : Forces 14 118 11 [1,3,10,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step62142 : Forces 14 118 12 [1,3,0,10,0,0,0,6,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step62143 : Forces 14 118 12 [1,3,11,10,0,0,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step62144 : Forces 14 118 12 [1,3,0,10,11,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step107792 : Forces 14 118 13 [1,3,0,10,0,11,0,6,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107793 : Forces 14 118 13 [1,3,12,10,0,11,0,6,9,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step107794 : Forces 14 118 13 [1,3,0,10,12,11,0,6,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step107795 : Forces 14 118 13 [1,3,0,10,0,11,12,6,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step107796 : Forces 14 118 13 [1,3,0,10,0,11,0,6,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62145 : Forces 14 118 12 [1,3,0,10,0,11,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step107792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107793⟩, True.intro⟩, step107794⟩, True.intro⟩, step107795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62146 : Forces 14 118 12 [1,3,0,10,0,0,11,6,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62147 : Forces 14 118 12 [1,3,0,10,0,0,0,6,9,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32766 : Forces 14 118 11 [1,3,0,10,0,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step62142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62143⟩, True.intro⟩, step62144⟩, step62145⟩, step62146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62148 : Forces 14 118 12 [1,3,0,0,10,0,0,6,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step62149 : Forces 14 118 12 [1,3,11,0,10,0,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step62150 : Forces 14 118 12 [1,3,0,11,10,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step62151 : Forces 14 118 12 [1,3,0,0,10,11,0,6,9,8,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step62152 : Forces 14 118 12 [1,3,0,0,10,0,11,6,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62153 : Forces 14 118 12 [1,3,0,0,10,0,0,6,9,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step32767 : Forces 14 118 11 [1,3,0,0,10,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step62148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62149⟩, step62150⟩, True.intro⟩, step62151⟩, step62152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62154 : Forces 14 118 12 [1,3,0,0,0,10,0,6,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62155 : Forces 14 118 12 [1,3,11,0,0,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107797 : Forces 14 118 13 [1,3,0,11,0,10,0,6,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107798 : Forces 14 118 13 [1,3,12,11,0,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 23 ?_
  decide +kernel

theorem step107799 : Forces 14 118 13 [1,3,0,11,12,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step147252 : Forces 14 118 14 [1,3,0,11,0,10,12,6,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147253 : Forces 14 118 14 [1,3,13,11,0,10,12,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147254 : Forces 14 118 14 [1,3,0,11,13,10,12,6,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step147255 : Forces 14 118 14 [1,3,0,11,0,10,12,6,9,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107800 : Forces 14 118 13 [1,3,0,11,0,10,12,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step147252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147253⟩, True.intro⟩, step147254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107801 : Forces 14 118 13 [1,3,0,11,0,10,0,6,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62156 : Forces 14 118 12 [1,3,0,11,0,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step107797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107798⟩, True.intro⟩, step107799⟩, True.intro⟩, step107800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62157 : Forces 14 118 12 [1,3,0,0,11,10,0,6,9,8,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step62158 : Forces 14 118 12 [1,3,0,0,0,10,11,6,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62159 : Forces 14 118 12 [1,3,0,0,0,10,0,6,9,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32768 : Forces 14 118 11 [1,3,0,0,0,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step62154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62155⟩, step62156⟩, step62157⟩, True.intro⟩, step62158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32769 : Forces 14 118 11 [1,3,0,0,0,0,10,6,9,8,0,5,2] [] Required := by
  refine priced 9996 [(81,p 0x6cd5a86ad2356816b39555134618830c2),(813,p 0x366ad4356918b41544f2c518828c2),(569,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step32770 : Forces 14 118 11 [1,3,0,0,0,0,0,6,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17526 : Forces 14 118 10 [1,3,0,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step32764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32765⟩, step32766⟩, step32767⟩, step32768⟩, step32769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17527 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,8,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step17528 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step17529 : Forces 14 118 10 [1,3,9,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
