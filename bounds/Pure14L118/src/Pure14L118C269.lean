import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28886 : Forces 14 118 11 [1,3,0,0,0,0,5,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step28887 : Forces 14 118 11 [1,3,10,0,0,0,5,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step53313 : Forces 14 118 12 [1,3,0,10,0,0,5,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53314 : Forces 14 118 12 [1,3,11,10,0,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step136010 : Forces 14 118 14 [1,3,0,10,11,0,5,7,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136011 : Forces 14 118 14 [1,3,13,10,11,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162514 : Forces 14 118 15 [1,3,0,10,11,13,5,7,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162515 : Forces 14 118 15 [1,3,14,10,11,13,5,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162516 : Forces 14 118 15 [1,3,0,10,11,13,5,7,14,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step162517 : Forces 14 118 15 [1,3,0,10,11,13,5,7,0,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step136012 : Forces 14 118 14 [1,3,0,10,11,13,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step162514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162516⟩, step162517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162518 : Forces 14 118 15 [1,3,0,10,11,0,5,7,13,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162519 : Forces 14 118 15 [1,3,14,10,11,0,5,7,13,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162520 : Forces 14 118 15 [1,3,0,10,11,14,5,7,13,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step181173 : Forces 14 118 17 [1,3,0,10,11,0,5,7,13,14,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step181174 : Forces 14 118 17 [1,3,16,10,11,0,5,7,13,14,9,6,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step181175 : Forces 14 118 17 [1,3,0,10,11,16,5,7,13,14,9,6,2] [] Required := by
  refine collision 3 7 8 12 42 ?_
  decide +kernel

theorem step174430 : Forces 14 118 16 [1,3,0,10,11,0,5,7,13,14,9,6,2] [] Required := by
  refine splitGap ?_ step181173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181174⟩, True.intro⟩, True.intro⟩, step181175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162521 : Forces 14 118 15 [1,3,0,10,11,0,5,7,13,14,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174430
  decide +kernel

theorem step136013 : Forces 14 118 14 [1,3,0,10,11,0,5,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step162518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162519⟩, True.intro⟩, True.intro⟩, step162520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162522 : Forces 14 118 15 [1,3,0,10,11,0,5,7,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162523 : Forces 14 118 15 [1,3,14,10,11,0,5,7,0,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162524 : Forces 14 118 15 [1,3,0,10,11,14,5,7,0,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step162525 : Forces 14 118 15 [1,3,0,10,11,0,5,7,14,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step136014 : Forces 14 118 14 [1,3,0,10,11,0,5,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step162522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162523⟩, True.intro⟩, True.intro⟩, step162524⟩, True.intro⟩, True.intro⟩, step162525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92709 : Forces 14 118 13 [1,3,0,10,11,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step136010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136011⟩, True.intro⟩, True.intro⟩, step136012⟩, True.intro⟩, True.intro⟩, step136013⟩, step136014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53315 : Forces 14 118 12 [1,3,0,10,11,0,5,7,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92709
  decide +kernel

theorem step53316 : Forces 14 118 12 [1,3,0,10,0,11,5,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step136015 : Forces 14 118 14 [1,3,0,10,0,0,5,7,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step136016 : Forces 14 118 14 [1,3,13,10,0,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136017 : Forces 14 118 14 [1,3,0,10,13,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step136018 : Forces 14 118 14 [1,3,0,10,0,13,5,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136019 : Forces 14 118 14 [1,3,0,10,0,0,5,7,11,13,9,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92710 : Forces 14 118 13 [1,3,0,10,0,0,5,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step136015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136016⟩, True.intro⟩, step136017⟩, step136018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53317 : Forces 14 118 12 [1,3,0,10,0,0,5,7,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92710
  decide +kernel

theorem step136020 : Forces 14 118 14 [1,3,0,10,0,0,5,7,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step136021 : Forces 14 118 14 [1,3,13,10,0,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162526 : Forces 14 118 15 [1,3,0,10,13,0,5,7,0,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162527 : Forces 14 118 15 [1,3,14,10,13,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162528 : Forces 14 118 15 [1,3,0,10,13,14,5,7,0,11,9,6,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step162529 : Forces 14 118 15 [1,3,0,10,13,0,5,7,14,11,9,6,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step136022 : Forces 14 118 14 [1,3,0,10,13,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step162526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162527⟩, True.intro⟩, True.intro⟩, step162528⟩, True.intro⟩, True.intro⟩, step162529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136023 : Forces 14 118 14 [1,3,0,10,0,13,5,7,0,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step136024 : Forces 14 118 14 [1,3,0,10,0,0,5,7,13,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step92711 : Forces 14 118 13 [1,3,0,10,0,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step136020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136021⟩, True.intro⟩, step136022⟩, step136023⟩, True.intro⟩, True.intro⟩, step136024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53318 : Forces 14 118 12 [1,3,0,10,0,0,5,7,0,11,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92711
  decide +kernel

theorem step28888 : Forces 14 118 11 [1,3,0,10,0,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step53313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53314⟩, True.intro⟩, step53315⟩, step53316⟩, True.intro⟩, True.intro⟩, step53317⟩, step53318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53319 : Forces 14 118 12 [1,3,0,0,10,0,5,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53320 : Forces 14 118 12 [1,3,11,0,10,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step136025 : Forces 14 118 14 [1,3,0,11,10,0,5,7,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136026 : Forces 14 118 14 [1,3,13,11,10,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162530 : Forces 14 118 15 [1,3,0,11,10,13,5,7,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162531 : Forces 14 118 15 [1,3,14,11,10,13,5,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162532 : Forces 14 118 15 [1,3,0,11,10,13,5,7,14,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step162533 : Forces 14 118 15 [1,3,0,11,10,13,5,7,0,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step136027 : Forces 14 118 14 [1,3,0,11,10,13,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step162530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162532⟩, step162533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162534 : Forces 14 118 15 [1,3,0,11,10,0,5,7,13,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162535 : Forces 14 118 15 [1,3,14,11,10,0,5,7,13,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181176 : Forces 14 118 17 [1,3,0,11,10,14,5,7,13,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181177 : Forces 14 118 17 [1,3,16,11,10,14,5,7,13,0,9,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181178 : Forces 14 118 17 [1,3,0,11,10,14,5,7,13,16,9,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step174431 : Forces 14 118 16 [1,3,0,11,10,14,5,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step181176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162536 : Forces 14 118 15 [1,3,0,11,10,14,5,7,13,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174431
  decide +kernel

theorem step181179 : Forces 14 118 17 [1,3,0,11,10,0,5,7,13,14,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step181180 : Forces 14 118 17 [1,3,16,11,10,0,5,7,13,14,9,6,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step181181 : Forces 14 118 17 [1,3,0,11,10,16,5,7,13,14,9,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174432 : Forces 14 118 16 [1,3,0,11,10,0,5,7,13,14,9,6,2] [] Required := by
  refine splitGap ?_ step181179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181180⟩, True.intro⟩, True.intro⟩, step181181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162537 : Forces 14 118 15 [1,3,0,11,10,0,5,7,13,14,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174432
  decide +kernel

theorem step136028 : Forces 14 118 14 [1,3,0,11,10,0,5,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step162534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162535⟩, True.intro⟩, True.intro⟩, step162536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162538 : Forces 14 118 15 [1,3,0,11,10,0,5,7,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162539 : Forces 14 118 15 [1,3,14,11,10,0,5,7,0,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181182 : Forces 14 118 17 [1,3,0,11,10,14,5,7,0,13,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181183 : Forces 14 118 17 [1,3,16,11,10,14,5,7,0,13,9,6,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step181184 : Forces 14 118 17 [1,3,0,11,10,14,5,7,16,13,9,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step174433 : Forces 14 118 16 [1,3,0,11,10,14,5,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step181182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162540 : Forces 14 118 15 [1,3,0,11,10,14,5,7,0,13,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174433
  decide +kernel

theorem step162541 : Forces 14 118 15 [1,3,0,11,10,0,5,7,14,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step136029 : Forces 14 118 14 [1,3,0,11,10,0,5,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step162538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162539⟩, True.intro⟩, True.intro⟩, step162540⟩, True.intro⟩, True.intro⟩, step162541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92712 : Forces 14 118 13 [1,3,0,11,10,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step136025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136026⟩, True.intro⟩, True.intro⟩, step136027⟩, True.intro⟩, True.intro⟩, step136028⟩, step136029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53321 : Forces 14 118 12 [1,3,0,11,10,0,5,7,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92712
  decide +kernel

theorem step53322 : Forces 14 118 12 [1,3,0,0,10,11,5,7,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x2a99294091c318818c2),(2,p 0x5494a42108)] ?_
  decide +kernel

theorem step136030 : Forces 14 118 14 [1,3,0,0,10,0,5,7,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step136031 : Forces 14 118 14 [1,3,13,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136032 : Forces 14 118 14 [1,3,0,13,10,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step136033 : Forces 14 118 14 [1,3,0,0,10,13,5,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136034 : Forces 14 118 14 [1,3,0,0,10,0,5,7,11,13,9,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92713 : Forces 14 118 13 [1,3,0,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step136030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136031⟩, step136032⟩, True.intro⟩, step136033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53323 : Forces 14 118 12 [1,3,0,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92713
  decide +kernel

theorem step136035 : Forces 14 118 14 [1,3,0,0,10,0,5,7,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136036 : Forces 14 118 14 [1,3,13,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162542 : Forces 14 118 15 [1,3,0,13,10,0,5,7,0,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162543 : Forces 14 118 15 [1,3,14,13,10,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162544 : Forces 14 118 15 [1,3,0,13,10,14,5,7,0,11,9,6,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step162545 : Forces 14 118 15 [1,3,0,13,10,0,5,7,14,11,9,6,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step136037 : Forces 14 118 14 [1,3,0,13,10,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step162542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162543⟩, True.intro⟩, True.intro⟩, step162544⟩, True.intro⟩, True.intro⟩, step162545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136038 : Forces 14 118 14 [1,3,0,0,10,13,5,7,0,11,9,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step136039 : Forces 14 118 14 [1,3,0,0,10,0,5,7,13,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step92714 : Forces 14 118 13 [1,3,0,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step136035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136036⟩, step136037⟩, True.intro⟩, step136038⟩, True.intro⟩, True.intro⟩, step136039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53324 : Forces 14 118 12 [1,3,0,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine advance 6 8 ?_ step92714
  decide +kernel

theorem step28889 : Forces 14 118 11 [1,3,0,0,10,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step53319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53320⟩, step53321⟩, True.intro⟩, step53322⟩, True.intro⟩, True.intro⟩, step53323⟩, step53324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28890 : Forces 14 118 11 [1,3,0,0,0,10,5,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28891 : Forces 14 118 11 [1,3,0,0,0,0,5,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28892 : Forces 14 118 11 [1,3,0,0,0,0,5,7,0,10,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729281293913cb24418820c2),(1,p 0x1525281293913cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step15385 : Forces 14 118 10 [1,3,0,0,0,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28887⟩, step28888⟩, step28889⟩, step28890⟩, True.intro⟩, True.intro⟩, step28891⟩, step28892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15386 : Forces 14 118 10 [1,3,0,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step28893 : Forces 14 118 11 [1,3,9,0,0,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step28894 : Forces 14 118 11 [1,3,9,10,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaa52924c941c79a2948),(1,p 0x17294a1a294a)] ?_
  decide +kernel

theorem step53325 : Forces 14 118 12 [1,3,9,0,10,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step53326 : Forces 14 118 12 [1,3,9,11,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step53327 : Forces 14 118 12 [1,3,9,0,10,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step53328 : Forces 14 118 12 [1,3,9,0,10,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step162546 : Forces 14 118 15 [1,3,9,0,10,0,5,0,7,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162547 : Forces 14 118 15 [1,3,9,14,10,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step174434 : Forces 14 118 16 [1,3,9,0,10,14,5,0,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174435 : Forces 14 118 16 [1,3,9,15,10,14,5,0,7,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step181185 : Forces 14 118 17 [1,3,9,0,10,14,5,15,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181186 : Forces 14 118 17 [1,3,9,16,10,14,5,15,7,11,0,6,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step181187 : Forces 14 118 17 [1,3,9,0,10,14,5,15,7,11,16,6,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step174436 : Forces 14 118 16 [1,3,9,0,10,14,5,15,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step181185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181188 : Forces 14 118 17 [1,3,9,0,10,14,5,0,7,11,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181189 : Forces 14 118 17 [1,3,9,16,10,14,5,0,7,11,15,6,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step181190 : Forces 14 118 17 [1,3,9,0,10,14,5,16,7,11,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step174437 : Forces 14 118 16 [1,3,9,0,10,14,5,0,7,11,15,6,2] [] Required := by
  refine splitGap ?_ step181188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162548 : Forces 14 118 15 [1,3,9,0,10,14,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174436⟩, True.intro⟩, True.intro⟩, step174437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174438 : Forces 14 118 16 [1,3,9,0,10,0,5,14,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174439 : Forces 14 118 16 [1,3,9,15,10,0,5,14,7,11,0,6,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step181191 : Forces 14 118 17 [1,3,9,0,10,15,5,14,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181192 : Forces 14 118 17 [1,3,9,16,10,15,5,14,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step181193 : Forces 14 118 17 [1,3,9,0,10,15,5,14,7,11,16,6,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step174440 : Forces 14 118 16 [1,3,9,0,10,15,5,14,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step181191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174441 : Forces 14 118 16 [1,3,9,0,10,0,5,14,7,11,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step162549 : Forces 14 118 15 [1,3,9,0,10,0,5,14,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174439⟩, True.intro⟩, step174440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162550 : Forces 14 118 15 [1,3,9,0,10,0,5,0,7,11,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step136040 : Forces 14 118 14 [1,3,9,0,10,0,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step162546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162547⟩, True.intro⟩, step162548⟩, True.intro⟩, step162549⟩, True.intro⟩, True.intro⟩, step162550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92715 : Forces 14 118 13 [1,3,9,0,10,0,5,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136040
  decide +kernel

theorem step53329 : Forces 14 118 12 [1,3,9,0,10,0,5,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92715
  decide +kernel

theorem step162551 : Forces 14 118 15 [1,3,9,0,10,0,5,0,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step162552 : Forces 14 118 15 [1,3,9,14,10,0,5,0,7,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0xd96a493250722398a),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step162553 : Forces 14 118 15 [1,3,9,0,10,14,5,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162554 : Forces 14 118 15 [1,3,9,0,10,0,5,14,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162555 : Forces 14 118 15 [1,3,9,0,10,0,5,0,7,14,11,6,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x99083873182108)] ?_
  decide +kernel

theorem step136041 : Forces 14 118 14 [1,3,9,0,10,0,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step162551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162552⟩, True.intro⟩, step162553⟩, True.intro⟩, step162554⟩, True.intro⟩, step162555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92716 : Forces 14 118 13 [1,3,9,0,10,0,5,0,7,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step136041
  decide +kernel

theorem step53330 : Forces 14 118 12 [1,3,9,0,10,0,5,0,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step92716
  decide +kernel

theorem step28895 : Forces 14 118 11 [1,3,9,0,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53326⟩, True.intro⟩, step53327⟩, True.intro⟩, step53328⟩, True.intro⟩, step53329⟩, step53330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28896 : Forces 14 118 11 [1,3,9,0,0,10,5,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step28897 : Forces 14 118 11 [1,3,9,0,0,0,5,10,7,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step53331 : Forces 14 118 12 [1,3,9,0,0,0,5,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step53332 : Forces 14 118 12 [1,3,9,11,0,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081e294a)] ?_
  decide +kernel

theorem step162556 : Forces 14 118 15 [1,3,9,0,11,0,5,0,7,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162557 : Forces 14 118 15 [1,3,9,14,11,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c73143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174442 : Forces 14 118 16 [1,3,9,0,11,14,5,0,7,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174443 : Forces 14 118 16 [1,3,9,15,11,14,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step181194 : Forces 14 118 17 [1,3,9,0,11,14,5,15,7,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181195 : Forces 14 118 17 [1,3,9,16,11,14,5,15,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step181196 : Forces 14 118 17 [1,3,9,0,11,14,5,15,7,10,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step174444 : Forces 14 118 16 [1,3,9,0,11,14,5,15,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step181194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174445 : Forces 14 118 16 [1,3,9,0,11,14,5,0,7,10,15,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step162558 : Forces 14 118 15 [1,3,9,0,11,14,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step174442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174444⟩, True.intro⟩, True.intro⟩, step174445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162559 : Forces 14 118 15 [1,3,9,0,11,0,5,14,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step162560 : Forces 14 118 15 [1,3,9,0,11,0,5,0,7,10,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step136042 : Forces 14 118 14 [1,3,9,0,11,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step162556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162557⟩, True.intro⟩, step162558⟩, True.intro⟩, step162559⟩, True.intro⟩, True.intro⟩, step162560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92717 : Forces 14 118 13 [1,3,9,0,11,0,5,0,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136042
  decide +kernel

theorem step53333 : Forces 14 118 12 [1,3,9,0,11,0,5,0,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92717
  decide +kernel

theorem step53334 : Forces 14 118 12 [1,3,9,0,0,11,5,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step53335 : Forces 14 118 12 [1,3,9,0,0,0,5,11,7,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50c5a49a268a41852082902),(1,p 0xd9ab50b5a499e58a41842082102),(1,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step53336 : Forces 14 118 12 [1,3,9,0,0,0,5,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28898 : Forces 14 118 11 [1,3,9,0,0,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step53331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53332⟩, step53333⟩, step53334⟩, True.intro⟩, step53335⟩, True.intro⟩, True.intro⟩, step53336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28899 : Forces 14 118 11 [1,3,9,0,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step15387 : Forces 14 118 10 [1,3,9,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28894⟩, step28895⟩, step28896⟩, True.intro⟩, step28897⟩, True.intro⟩, step28898⟩, step28899⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
