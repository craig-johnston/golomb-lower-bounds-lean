import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37513 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37514 : Forces 14 118 11 [1,6,10,4,0,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step70570 : Forces 14 118 12 [1,6,0,4,10,0,8,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70571 : Forces 14 118 12 [1,6,11,4,10,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step70572 : Forces 14 118 12 [1,6,0,4,10,11,8,9,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step117113 : Forces 14 118 13 [1,6,0,4,10,0,8,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117114 : Forces 14 118 13 [1,6,12,4,10,0,8,9,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step117115 : Forces 14 118 13 [1,6,0,4,10,12,8,9,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117116 : Forces 14 118 13 [1,6,0,4,10,0,8,9,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117117 : Forces 14 118 13 [1,6,0,4,10,0,8,9,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70573 : Forces 14 118 12 [1,6,0,4,10,0,8,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117114⟩, True.intro⟩, True.intro⟩, step117115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117116⟩, step117117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70574 : Forces 14 118 12 [1,6,0,4,10,0,8,9,0,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46ca4a0524e4c8314418834518828c2),(527,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step70575 : Forces 14 118 12 [1,6,0,4,10,0,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37515 : Forces 14 118 11 [1,6,0,4,10,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70571⟩, True.intro⟩, True.intro⟩, step70572⟩, True.intro⟩, True.intro⟩, step70573⟩, step70574⟩, step70575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70576 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70577 : Forces 14 118 12 [1,6,11,4,0,10,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step70578 : Forces 14 118 12 [1,6,0,4,11,10,8,9,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step117118 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117119 : Forces 14 118 13 [1,6,12,4,0,10,8,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step117120 : Forces 14 118 13 [1,6,0,4,12,10,8,9,11,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step152166 : Forces 14 118 14 [1,6,0,4,0,10,8,9,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152167 : Forces 14 118 14 [1,6,13,4,0,10,8,9,11,12,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152168 : Forces 14 118 14 [1,6,0,4,13,10,8,9,11,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step152169 : Forces 14 118 14 [1,6,0,4,0,10,8,9,11,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117121 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152167⟩, True.intro⟩, step152168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117122 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70579 : Forces 14 118 12 [1,6,0,4,0,10,8,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117119⟩, True.intro⟩, step117120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117121⟩, step117122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117123 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117124 : Forces 14 118 13 [1,6,12,4,0,10,8,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step117125 : Forces 14 118 13 [1,6,0,4,12,10,8,9,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152170 : Forces 14 118 14 [1,6,0,4,0,10,8,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152171 : Forces 14 118 14 [1,6,13,4,0,10,8,9,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152172 : Forces 14 118 14 [1,6,0,4,13,10,8,9,12,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step152173 : Forces 14 118 14 [1,6,0,4,0,10,8,9,12,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117126 : Forces 14 118 13 [1,6,0,4,0,10,8,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152171⟩, True.intro⟩, step152172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117127 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70580 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117124⟩, True.intro⟩, step117125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117126⟩, True.intro⟩, step117127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117128 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117129 : Forces 14 118 13 [1,6,12,4,0,10,8,9,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117130 : Forces 14 118 13 [1,6,0,4,12,10,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152174 : Forces 14 118 14 [1,6,0,4,0,10,8,9,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152175 : Forces 14 118 14 [1,6,13,4,0,10,8,9,12,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step152176 : Forces 14 118 14 [1,6,0,4,13,10,8,9,12,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152177 : Forces 14 118 14 [1,6,0,4,0,10,8,9,12,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117131 : Forces 14 118 13 [1,6,0,4,0,10,8,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152175⟩, True.intro⟩, step152176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152178 : Forces 14 118 14 [1,6,0,4,0,10,8,9,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152179 : Forces 14 118 14 [1,6,13,4,0,10,8,9,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 11 23 ?_
  decide +kernel

theorem step152180 : Forces 14 118 14 [1,6,0,4,13,10,8,9,0,12,11,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step152181 : Forces 14 118 14 [1,6,0,4,0,10,8,9,13,12,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1e39482c418820c2),(1053,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step117132 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step152178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152179⟩, True.intro⟩, step152180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70581 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117129⟩, True.intro⟩, step117130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117131⟩, step117132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37516 : Forces 14 118 11 [1,6,0,4,0,10,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70577⟩, True.intro⟩, step70578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70579⟩, step70580⟩, step70581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70582 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70583 : Forces 14 118 12 [1,6,11,4,0,0,8,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step117133 : Forces 14 118 13 [1,6,0,4,11,0,8,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117134 : Forces 14 118 13 [1,6,12,4,11,0,8,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117135 : Forces 14 118 13 [1,6,0,4,11,12,8,9,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117136 : Forces 14 118 13 [1,6,0,4,11,0,8,9,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117137 : Forces 14 118 13 [1,6,0,4,11,0,8,9,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70584 : Forces 14 118 12 [1,6,0,4,11,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117134⟩, True.intro⟩, True.intro⟩, step117135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117136⟩, step117137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70585 : Forces 14 118 12 [1,6,0,4,0,11,8,9,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step117138 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117139 : Forces 14 118 13 [1,6,12,4,0,0,8,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117140 : Forces 14 118 13 [1,6,0,4,12,0,8,9,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152182 : Forces 14 118 14 [1,6,0,4,0,12,8,9,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152183 : Forces 14 118 14 [1,6,13,4,0,12,8,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152184 : Forces 14 118 14 [1,6,0,4,13,12,8,9,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152185 : Forces 14 118 14 [1,6,0,4,0,12,8,9,10,11,13,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117141 : Forces 14 118 13 [1,6,0,4,0,12,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step152182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152183⟩, True.intro⟩, step152184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117142 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70586 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step117138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117139⟩, True.intro⟩, step117140⟩, step117141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117143 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117144 : Forces 14 118 13 [1,6,12,4,0,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117145 : Forces 14 118 13 [1,6,0,4,12,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152186 : Forces 14 118 14 [1,6,0,4,0,12,8,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152187 : Forces 14 118 14 [1,6,13,4,0,12,8,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152188 : Forces 14 118 14 [1,6,0,4,13,12,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152189 : Forces 14 118 14 [1,6,0,4,0,12,8,9,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117146 : Forces 14 118 13 [1,6,0,4,0,12,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152187⟩, True.intro⟩, step152188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117147 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,12,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x9a231482c518820c2)] ?_
  decide +kernel

theorem step70587 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117144⟩, True.intro⟩, step117145⟩, step117146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37517 : Forces 14 118 11 [1,6,0,4,0,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70583⟩, True.intro⟩, step70584⟩, step70585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70586⟩, step70587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70588 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70589 : Forces 14 118 12 [1,6,11,4,0,0,8,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step70590 : Forces 14 118 12 [1,6,0,4,11,0,8,9,0,10,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad454a4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117148 : Forces 14 118 13 [1,6,0,4,0,11,8,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117149 : Forces 14 118 13 [1,6,12,4,0,11,8,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117150 : Forces 14 118 13 [1,6,0,4,12,11,8,9,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152190 : Forces 14 118 14 [1,6,0,4,0,11,8,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152191 : Forces 14 118 14 [1,6,13,4,0,11,8,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step152192 : Forces 14 118 14 [1,6,0,4,13,11,8,9,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152193 : Forces 14 118 14 [1,6,0,4,0,11,8,9,12,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step117151 : Forces 14 118 13 [1,6,0,4,0,11,8,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152191⟩, True.intro⟩, step152192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117152 : Forces 14 118 13 [1,6,0,4,0,11,8,9,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70591 : Forces 14 118 12 [1,6,0,4,0,11,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step117148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117149⟩, True.intro⟩, step117150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117151⟩, True.intro⟩, step117152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117153 : Forces 14 118 13 [1,6,0,4,0,0,8,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117154 : Forces 14 118 13 [1,6,12,4,0,0,8,9,11,10,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a862d24cf1ca40a51852882942),(715,p 0xd9ab5113462902946)] ?_
  decide +kernel

theorem step117155 : Forces 14 118 13 [1,6,0,4,12,0,8,9,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117156 : Forces 14 118 13 [1,6,0,4,0,12,8,9,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117157 : Forces 14 118 13 [1,6,0,4,0,0,8,9,11,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70592 : Forces 14 118 12 [1,6,0,4,0,0,8,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step117153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117154⟩, True.intro⟩, step117155⟩, step117156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117158 : Forces 14 118 13 [1,6,0,4,0,0,8,9,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step117159 : Forces 14 118 13 [1,6,12,4,0,0,8,9,0,10,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117160 : Forces 14 118 13 [1,6,0,4,12,0,8,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152194 : Forces 14 118 14 [1,6,0,4,0,12,8,9,0,10,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152195 : Forces 14 118 14 [1,6,13,4,0,12,8,9,0,10,11,3,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step152196 : Forces 14 118 14 [1,6,0,4,13,12,8,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152197 : Forces 14 118 14 [1,6,0,4,0,12,8,9,13,10,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117161 : Forces 14 118 13 [1,6,0,4,0,12,8,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step152194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152195⟩, True.intro⟩, step152196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117162 : Forces 14 118 13 [1,6,0,4,0,0,8,9,12,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step70593 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step117158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117159⟩, True.intro⟩, step117160⟩, step117161⟩, True.intro⟩, True.intro⟩, step117162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37518 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70589⟩, True.intro⟩, step70590⟩, step70591⟩, True.intro⟩, True.intro⟩, step70592⟩, True.intro⟩, step70593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70594 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70595 : Forces 14 118 12 [1,6,11,4,0,0,8,9,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70596 : Forces 14 118 12 [1,6,0,4,11,0,8,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117163 : Forces 14 118 13 [1,6,0,4,0,11,8,9,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117164 : Forces 14 118 13 [1,6,12,4,0,11,8,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117165 : Forces 14 118 13 [1,6,0,4,12,11,8,9,0,0,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5494a04a4e2c418820c2),(2857,p 0x2a4a52)] ?_
  decide +kernel

theorem step169403 : Forces 14 118 15 [1,6,0,4,0,11,8,9,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169404 : Forces 14 118 15 [1,6,14,4,0,11,8,9,12,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step169405 : Forces 14 118 15 [1,6,0,4,14,11,8,9,12,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step169406 : Forces 14 118 15 [1,6,0,4,0,11,8,9,12,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152198 : Forces 14 118 14 [1,6,0,4,0,11,8,9,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169404⟩, True.intro⟩, step169405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117166 : Forces 14 118 13 [1,6,0,4,0,11,8,9,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152198
  decide +kernel

theorem step169407 : Forces 14 118 15 [1,6,0,4,0,11,8,9,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step169408 : Forces 14 118 15 [1,6,14,4,0,11,8,9,0,12,10,3,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step169409 : Forces 14 118 15 [1,6,0,4,14,11,8,9,0,12,10,3,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step169410 : Forces 14 118 15 [1,6,0,4,0,11,8,9,14,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step152199 : Forces 14 118 14 [1,6,0,4,0,11,8,9,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step169407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169408⟩, True.intro⟩, step169409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117167 : Forces 14 118 13 [1,6,0,4,0,11,8,9,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152199
  decide +kernel

theorem step70597 : Forces 14 118 12 [1,6,0,4,0,11,8,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117164⟩, True.intro⟩, step117165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117166⟩, step117167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117168 : Forces 14 118 13 [1,6,0,4,0,0,8,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117169 : Forces 14 118 13 [1,6,12,4,0,0,8,9,11,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca5247962948),(1,p 0xa5286962948)] ?_
  decide +kernel

theorem step169411 : Forces 14 118 15 [1,6,0,4,12,0,8,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169412 : Forces 14 118 15 [1,6,14,4,12,0,8,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step186593 : Forces 14 118 19 [1,6,0,4,12,14,8,9,11,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186594 : Forces 14 118 19 [1,6,18,4,12,14,8,9,11,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step186595 : Forces 14 118 19 [1,6,0,4,12,14,8,9,11,18,10,3,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step185838 : Forces 14 118 18 [1,6,0,4,12,14,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step186593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183760 : Forces 14 118 17 [1,6,0,4,12,14,8,9,11,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step185838
  decide +kernel

theorem step178456 : Forces 14 118 16 [1,6,0,4,12,14,8,9,11,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183760
  decide +kernel

theorem step169413 : Forces 14 118 15 [1,6,0,4,12,14,8,9,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178456
  decide +kernel

theorem step169414 : Forces 14 118 15 [1,6,0,4,12,0,8,9,11,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152200 : Forces 14 118 14 [1,6,0,4,12,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169412⟩, True.intro⟩, True.intro⟩, step169413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117170 : Forces 14 118 13 [1,6,0,4,12,0,8,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152200
  decide +kernel

theorem step117171 : Forces 14 118 13 [1,6,0,4,0,12,8,9,11,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117172 : Forces 14 118 13 [1,6,0,4,0,0,8,9,11,12,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x9a231482c518820c2)] ?_
  decide +kernel

theorem step70598 : Forces 14 118 12 [1,6,0,4,0,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117169⟩, True.intro⟩, step117170⟩, step117171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117173 : Forces 14 118 13 [1,6,0,4,0,0,8,9,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step117174 : Forces 14 118 13 [1,6,12,4,0,0,8,9,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step117175 : Forces 14 118 13 [1,6,0,4,12,0,8,9,0,11,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x5ca4a04a4e44731431882c418820c2),(1428,p 0x94a4318c)] ?_
  decide +kernel

theorem step169415 : Forces 14 118 15 [1,6,0,4,0,12,8,9,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step169416 : Forces 14 118 15 [1,6,14,4,0,12,8,9,0,11,10,3,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step169417 : Forces 14 118 15 [1,6,0,4,14,12,8,9,0,11,10,3,2] [] Required := by
  refine collision 4 6 9 13 26 ?_
  decide +kernel

theorem step169418 : Forces 14 118 15 [1,6,0,4,0,12,8,9,14,11,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step152201 : Forces 14 118 14 [1,6,0,4,0,12,8,9,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step169415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169416⟩, True.intro⟩, step169417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117176 : Forces 14 118 13 [1,6,0,4,0,12,8,9,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152201
  decide +kernel

theorem step117177 : Forces 14 118 13 [1,6,0,4,0,0,8,9,12,11,10,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step70599 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step117173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117174⟩, True.intro⟩, step117175⟩, step117176⟩, True.intro⟩, True.intro⟩, step117177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37519 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70595⟩, True.intro⟩, step70596⟩, step70597⟩, True.intro⟩, True.intro⟩, step70598⟩, step70599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20261 : Forces 14 118 10 [1,6,0,4,0,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37514⟩, True.intro⟩, step37515⟩, step37516⟩, True.intro⟩, True.intro⟩, step37517⟩, step37518⟩, step37519⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
