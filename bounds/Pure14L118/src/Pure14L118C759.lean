import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37520 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37521 : Forces 14 118 11 [1,6,10,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step70600 : Forces 14 118 12 [1,6,0,4,10,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step70601 : Forces 14 118 12 [1,6,11,4,10,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70602 : Forces 14 118 12 [1,6,0,4,10,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step117178 : Forces 14 118 13 [1,6,0,4,10,0,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117179 : Forces 14 118 13 [1,6,12,4,10,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117180 : Forces 14 118 13 [1,6,0,4,10,12,8,11,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117181 : Forces 14 118 13 [1,6,0,4,10,0,8,11,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152202 : Forces 14 118 14 [1,6,0,4,10,0,8,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step152203 : Forces 14 118 14 [1,6,13,4,10,0,8,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152204 : Forces 14 118 14 [1,6,0,4,10,13,8,11,9,0,12,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step152205 : Forces 14 118 14 [1,6,0,4,10,0,8,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step117182 : Forces 14 118 13 [1,6,0,4,10,0,8,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step152202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152203⟩, True.intro⟩, True.intro⟩, step152204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70603 : Forces 14 118 12 [1,6,0,4,10,0,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117179⟩, True.intro⟩, True.intro⟩, step117180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117181⟩, step117182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70604 : Forces 14 118 12 [1,6,0,4,10,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step70605 : Forces 14 118 12 [1,6,0,4,10,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37522 : Forces 14 118 11 [1,6,0,4,10,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70601⟩, True.intro⟩, True.intro⟩, step70602⟩, True.intro⟩, step70603⟩, True.intro⟩, step70604⟩, step70605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70606 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70607 : Forces 14 118 12 [1,6,11,4,0,10,8,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70608 : Forces 14 118 12 [1,6,0,4,11,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step117183 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117184 : Forces 14 118 13 [1,6,12,4,0,10,8,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117185 : Forces 14 118 13 [1,6,0,4,12,10,8,11,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step152206 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152207 : Forces 14 118 14 [1,6,13,4,0,10,8,11,9,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step152208 : Forces 14 118 14 [1,6,0,4,13,10,8,11,9,12,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step152209 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117186 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step152206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152207⟩, True.intro⟩, step152208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152210 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152211 : Forces 14 118 14 [1,6,13,4,0,10,8,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152212 : Forces 14 118 14 [1,6,0,4,13,10,8,11,9,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152213 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step117187 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step152210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152211⟩, True.intro⟩, step152212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70609 : Forces 14 118 12 [1,6,0,4,0,10,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117184⟩, True.intro⟩, step117185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117186⟩, step117187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70610 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step117188 : Forces 14 118 13 [1,6,0,4,0,10,8,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117189 : Forces 14 118 13 [1,6,12,4,0,10,8,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117190 : Forces 14 118 13 [1,6,0,4,12,10,8,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152214 : Forces 14 118 14 [1,6,0,4,0,10,8,12,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152215 : Forces 14 118 14 [1,6,13,4,0,10,8,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step178457 : Forces 14 118 16 [1,6,0,4,13,10,8,12,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178458 : Forces 14 118 16 [1,6,15,4,13,10,8,12,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step178459 : Forces 14 118 16 [1,6,0,4,13,10,8,12,9,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step169419 : Forces 14 118 15 [1,6,0,4,13,10,8,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step178457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152216 : Forces 14 118 14 [1,6,0,4,13,10,8,12,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169419
  decide +kernel

theorem step152217 : Forces 14 118 14 [1,6,0,4,0,10,8,12,9,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117191 : Forces 14 118 13 [1,6,0,4,0,10,8,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152215⟩, True.intro⟩, step152216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117192 : Forces 14 118 13 [1,6,0,4,0,10,8,0,9,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70611 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117189⟩, True.intro⟩, step117190⟩, True.intro⟩, True.intro⟩, step117191⟩, True.intro⟩, step117192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37523 : Forces 14 118 11 [1,6,0,4,0,10,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70607⟩, True.intro⟩, step70608⟩, True.intro⟩, True.intro⟩, step70609⟩, True.intro⟩, step70610⟩, step70611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70612 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70613 : Forces 14 118 12 [1,6,11,4,0,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step117193 : Forces 14 118 13 [1,6,0,4,11,0,8,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117194 : Forces 14 118 13 [1,6,12,4,11,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117195 : Forces 14 118 13 [1,6,0,4,11,12,8,10,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117196 : Forces 14 118 13 [1,6,0,4,11,0,8,10,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117197 : Forces 14 118 13 [1,6,0,4,11,0,8,10,9,0,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step70614 : Forces 14 118 12 [1,6,0,4,11,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117194⟩, True.intro⟩, True.intro⟩, step117195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117196⟩, step117197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70615 : Forces 14 118 12 [1,6,0,4,0,11,8,10,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step70616 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step117198 : Forces 14 118 13 [1,6,0,4,0,0,8,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117199 : Forces 14 118 13 [1,6,12,4,0,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117200 : Forces 14 118 13 [1,6,0,4,12,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152218 : Forces 14 118 14 [1,6,0,4,0,12,8,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152219 : Forces 14 118 14 [1,6,13,4,0,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step178460 : Forces 14 118 16 [1,6,0,4,13,12,8,10,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178461 : Forces 14 118 16 [1,6,15,4,13,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178462 : Forces 14 118 16 [1,6,0,4,13,12,8,10,9,15,11,3,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step169420 : Forces 14 118 15 [1,6,0,4,13,12,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step178460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152220 : Forces 14 118 14 [1,6,0,4,13,12,8,10,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169420
  decide +kernel

theorem step152221 : Forces 14 118 14 [1,6,0,4,0,12,8,10,9,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117201 : Forces 14 118 13 [1,6,0,4,0,12,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152219⟩, True.intro⟩, step152220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117202 : Forces 14 118 13 [1,6,0,4,0,0,8,10,9,12,11,3,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step70617 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117199⟩, True.intro⟩, step117200⟩, step117201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37524 : Forces 14 118 11 [1,6,0,4,0,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70613⟩, True.intro⟩, step70614⟩, step70615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70616⟩, step70617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37525 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step70618 : Forces 14 118 12 [1,6,0,4,0,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step70619 : Forces 14 118 12 [1,6,11,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70620 : Forces 14 118 12 [1,6,0,4,11,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117203 : Forces 14 118 13 [1,6,0,4,0,11,8,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117204 : Forces 14 118 13 [1,6,12,4,0,11,8,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117205 : Forces 14 118 13 [1,6,0,4,12,11,8,0,9,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step169421 : Forces 14 118 15 [1,6,0,4,0,11,8,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169422 : Forces 14 118 15 [1,6,14,4,0,11,8,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step169423 : Forces 14 118 15 [1,6,0,4,14,11,8,12,9,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step169424 : Forces 14 118 15 [1,6,0,4,0,11,8,12,9,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152222 : Forces 14 118 14 [1,6,0,4,0,11,8,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169422⟩, True.intro⟩, step169423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117206 : Forces 14 118 13 [1,6,0,4,0,11,8,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152222
  decide +kernel

theorem step117207 : Forces 14 118 13 [1,6,0,4,0,11,8,0,9,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70621 : Forces 14 118 12 [1,6,0,4,0,11,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117204⟩, True.intro⟩, step117205⟩, True.intro⟩, True.intro⟩, step117206⟩, True.intro⟩, step117207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117208 : Forces 14 118 13 [1,6,0,4,0,0,8,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117209 : Forces 14 118 13 [1,6,12,4,0,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step169425 : Forces 14 118 15 [1,6,0,4,12,0,8,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169426 : Forces 14 118 15 [1,6,14,4,12,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185839 : Forces 14 118 18 [1,6,0,4,12,14,8,11,9,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185840 : Forces 14 118 18 [1,6,17,4,12,14,8,11,9,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step185841 : Forces 14 118 18 [1,6,0,4,12,14,8,11,9,17,10,3,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step183761 : Forces 14 118 17 [1,6,0,4,12,14,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step185839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178463 : Forces 14 118 16 [1,6,0,4,12,14,8,11,9,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183761
  decide +kernel

theorem step169427 : Forces 14 118 15 [1,6,0,4,12,14,8,11,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178463
  decide +kernel

theorem step169428 : Forces 14 118 15 [1,6,0,4,12,0,8,11,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152223 : Forces 14 118 14 [1,6,0,4,12,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169426⟩, True.intro⟩, True.intro⟩, step169427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117210 : Forces 14 118 13 [1,6,0,4,12,0,8,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152223
  decide +kernel

theorem step117211 : Forces 14 118 13 [1,6,0,4,0,12,8,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117212 : Forces 14 118 13 [1,6,0,4,0,0,8,11,9,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step70622 : Forces 14 118 12 [1,6,0,4,0,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117209⟩, True.intro⟩, step117210⟩, step117211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70623 : Forces 14 118 12 [1,6,0,4,0,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step37526 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step70618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70619⟩, True.intro⟩, step70620⟩, step70621⟩, True.intro⟩, step70622⟩, True.intro⟩, step70623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20262 : Forces 14 118 10 [1,6,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37521⟩, True.intro⟩, step37522⟩, step37523⟩, True.intro⟩, step37524⟩, True.intro⟩, step37525⟩, step37526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37527 : Forces 14 118 11 [1,6,0,4,0,0,8,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37528 : Forces 14 118 11 [1,6,10,4,0,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd9ab51554941c89e3148)] ?_
  decide +kernel

theorem step37529 : Forces 14 118 11 [1,6,0,4,10,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step70624 : Forces 14 118 12 [1,6,0,4,0,10,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70625 : Forces 14 118 12 [1,6,11,4,0,10,8,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70626 : Forces 14 118 12 [1,6,0,4,11,10,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117213 : Forces 14 118 13 [1,6,0,4,0,10,8,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117214 : Forces 14 118 13 [1,6,12,4,0,10,8,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117215 : Forces 14 118 13 [1,6,0,4,12,10,8,11,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152224 : Forces 14 118 14 [1,6,0,4,0,10,8,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152225 : Forces 14 118 14 [1,6,13,4,0,10,8,11,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step152226 : Forces 14 118 14 [1,6,0,4,13,10,8,11,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step152227 : Forces 14 118 14 [1,6,0,4,0,10,8,11,12,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117216 : Forces 14 118 13 [1,6,0,4,0,10,8,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step152224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152225⟩, True.intro⟩, step152226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117217 : Forces 14 118 13 [1,6,0,4,0,10,8,11,0,9,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step70627 : Forces 14 118 12 [1,6,0,4,0,10,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117214⟩, True.intro⟩, step117215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117216⟩, True.intro⟩, step117217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70628 : Forces 14 118 12 [1,6,0,4,0,10,8,0,11,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step70629 : Forces 14 118 12 [1,6,0,4,0,10,8,0,0,9,11,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37530 : Forces 14 118 11 [1,6,0,4,0,10,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70625⟩, True.intro⟩, step70626⟩, True.intro⟩, True.intro⟩, step70627⟩, step70628⟩, True.intro⟩, step70629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70630 : Forces 14 118 12 [1,6,0,4,0,0,8,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70631 : Forces 14 118 12 [1,6,11,4,0,0,8,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70632 : Forces 14 118 12 [1,6,0,4,11,0,8,10,0,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad454a4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117218 : Forces 14 118 13 [1,6,0,4,0,11,8,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117219 : Forces 14 118 13 [1,6,12,4,0,11,8,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117220 : Forces 14 118 13 [1,6,0,4,12,11,8,10,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152228 : Forces 14 118 14 [1,6,0,4,0,11,8,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152229 : Forces 14 118 14 [1,6,13,4,0,11,8,10,12,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step152230 : Forces 14 118 14 [1,6,0,4,13,11,8,10,12,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step152231 : Forces 14 118 14 [1,6,0,4,0,11,8,10,12,9,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117221 : Forces 14 118 13 [1,6,0,4,0,11,8,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step152228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152229⟩, True.intro⟩, step152230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117222 : Forces 14 118 13 [1,6,0,4,0,11,8,10,0,9,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step70633 : Forces 14 118 12 [1,6,0,4,0,11,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117219⟩, True.intro⟩, step117220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117221⟩, True.intro⟩, step117222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70634 : Forces 14 118 12 [1,6,0,4,0,0,8,10,11,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step70635 : Forces 14 118 12 [1,6,0,4,0,0,8,10,0,9,11,3,2] [] Required := by
  refine priced 7 [(1,p 0xc94940949c89e39482c418820c2)] ?_
  decide +kernel

theorem step37531 : Forces 14 118 11 [1,6,0,4,0,0,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70631⟩, True.intro⟩, step70632⟩, step70633⟩, True.intro⟩, True.intro⟩, step70634⟩, True.intro⟩, step70635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37532 : Forces 14 118 11 [1,6,0,4,0,0,8,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step37533 : Forces 14 118 11 [1,6,0,4,0,0,8,0,0,9,10,3,2] [] Required := by
  refine priced 10000 [(1042,p 0x1b54941c89e39482c418820c2),(208,p 0x1554941c89e31482c418820c2),(208,p 0x154c841c79a314824418820c2),(625,p 0x21081a294a)] ?_
  decide +kernel

theorem step20263 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37528⟩, True.intro⟩, step37529⟩, step37530⟩, True.intro⟩, step37531⟩, step37532⟩, True.intro⟩, step37533⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
