import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28746 : Forces 14 118 11 [1,3,0,7,0,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step28747 : Forces 14 118 11 [1,3,10,7,0,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step52959 : Forces 14 118 12 [1,3,0,7,10,0,5,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step52960 : Forces 14 118 12 [1,3,11,7,10,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step52961 : Forces 14 118 12 [1,3,0,7,10,11,5,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(575,p 0x1b6db29281493894984a4a2c518828c2),(230,p 0x6db5ca4a04a4e2c418820c2),(344,p 0x6db5494a04a4e24418820c2),(115,p 0x6db5494a04a4e24418818c2),(115,p 0x6d75494a04a4e24418818c2)] ?_
  decide +kernel

theorem step52962 : Forces 14 118 12 [1,3,0,7,10,0,5,9,11,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52963 : Forces 14 118 12 [1,3,0,7,10,0,5,9,0,11,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step52964 : Forces 14 118 12 [1,3,0,7,10,0,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step28748 : Forces 14 118 11 [1,3,0,7,10,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step52959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52960⟩, True.intro⟩, True.intro⟩, step52961⟩, True.intro⟩, True.intro⟩, step52962⟩, step52963⟩, step52964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52965 : Forces 14 118 12 [1,3,0,7,0,10,5,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step52966 : Forces 14 118 12 [1,3,11,7,0,10,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step52967 : Forces 14 118 12 [1,3,0,7,11,10,5,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(575,p 0x1b6db29281493894984a4a2c518828c2),(230,p 0x6db5ca4a04a4e2c418820c2),(344,p 0x6db5494a04a4e24418820c2),(115,p 0x6db5494a04a4e24418818c2),(115,p 0x6d75494a04a4e24418818c2)] ?_
  decide +kernel

theorem step92368 : Forces 14 118 13 [1,3,0,7,0,10,5,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92369 : Forces 14 118 13 [1,3,12,7,0,10,5,9,11,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92370 : Forces 14 118 13 [1,3,0,7,12,10,5,9,11,0,0,6,2] [] Required := by
  refine priced 10000 [(575,p 0x36d9aa48a520528e2c518828c2),(230,p 0x1b6cb52452902c418820c2),(344,p 0xdb6529224418820c2),(115,p 0xdb6529224418818c2),(115,p 0xdae529224418818c2)] ?_
  decide +kernel

theorem step92371 : Forces 14 118 13 [1,3,0,7,0,10,5,9,11,12,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad42d692239482c518828c2),(392,p 0x366ad42d6922394824418820c2),(196,p 0x1b356a22394824418820c2),(785,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step92372 : Forces 14 118 13 [1,3,0,7,0,10,5,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52968 : Forces 14 118 12 [1,3,0,7,0,10,5,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step92368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92369⟩, True.intro⟩, step92370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92371⟩, step92372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52969 : Forces 14 118 12 [1,3,0,7,0,10,5,9,0,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step92373 : Forces 14 118 13 [1,3,0,7,0,10,5,9,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92374 : Forces 14 118 13 [1,3,12,7,0,10,5,9,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92375 : Forces 14 118 13 [1,3,0,7,12,10,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step135715 : Forces 14 118 14 [1,3,0,7,0,10,5,9,12,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135716 : Forces 14 118 14 [1,3,13,7,0,10,5,9,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135717 : Forces 14 118 14 [1,3,0,7,13,10,5,9,12,0,11,6,2] [] Required := by
  refine priced 7 [(1,p 0x6cb52452902c418820c2)] ?_
  decide +kernel

theorem step135718 : Forces 14 118 14 [1,3,0,7,0,10,5,9,12,13,11,6,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step92376 : Forces 14 118 13 [1,3,0,7,0,10,5,9,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step135715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135716⟩, True.intro⟩, step135717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92377 : Forces 14 118 13 [1,3,0,7,0,10,5,9,0,12,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52970 : Forces 14 118 12 [1,3,0,7,0,10,5,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step92373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92374⟩, True.intro⟩, step92375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92376⟩, step92377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28749 : Forces 14 118 11 [1,3,0,7,0,10,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step52965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52966⟩, True.intro⟩, step52967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52968⟩, step52969⟩, step52970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52971 : Forces 14 118 12 [1,3,0,7,0,0,5,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step52972 : Forces 14 118 12 [1,3,11,7,0,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step92378 : Forces 14 118 13 [1,3,0,7,11,0,5,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92379 : Forces 14 118 13 [1,3,12,7,11,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step92380 : Forces 14 118 13 [1,3,0,7,11,12,5,9,10,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step92381 : Forces 14 118 13 [1,3,0,7,11,0,5,9,10,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92382 : Forces 14 118 13 [1,3,0,7,11,0,5,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step52973 : Forces 14 118 12 [1,3,0,7,11,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step92378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92379⟩, True.intro⟩, True.intro⟩, step92380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92381⟩, step92382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92383 : Forces 14 118 13 [1,3,0,7,0,11,5,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92384 : Forces 14 118 13 [1,3,12,7,0,11,5,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step92385 : Forces 14 118 13 [1,3,0,7,12,11,5,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92386 : Forces 14 118 13 [1,3,0,7,0,11,5,9,10,12,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad42d692239482c518828c2),(392,p 0x366ad42d6922394824418820c2),(196,p 0x1b356a22394824418820c2),(785,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135719 : Forces 14 118 14 [1,3,0,7,0,11,5,9,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135720 : Forces 14 118 14 [1,3,13,7,0,11,5,9,10,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step135721 : Forces 14 118 14 [1,3,0,7,13,11,5,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135722 : Forces 14 118 14 [1,3,0,7,0,11,5,9,10,13,12,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step92387 : Forces 14 118 13 [1,3,0,7,0,11,5,9,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step135719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135720⟩, True.intro⟩, step135721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52974 : Forces 14 118 12 [1,3,0,7,0,11,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step92383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92384⟩, True.intro⟩, step92385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92386⟩, step92387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92388 : Forces 14 118 13 [1,3,0,7,0,0,5,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step92389 : Forces 14 118 13 [1,3,12,7,0,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step92390 : Forces 14 118 13 [1,3,0,7,12,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92391 : Forces 14 118 13 [1,3,0,7,0,12,5,9,10,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step92392 : Forces 14 118 13 [1,3,0,7,0,0,5,9,10,11,12,6,2] [] Required := by
  refine priced 9999 [(444,p 0xaa641482c518828c2),(223,p 0x9a239482c518828c2),(666,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step52975 : Forces 14 118 12 [1,3,0,7,0,0,5,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step92388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92389⟩, True.intro⟩, step92390⟩, step92391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52976 : Forces 14 118 12 [1,3,0,7,0,0,5,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28750 : Forces 14 118 11 [1,3,0,7,0,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step52971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52972⟩, True.intro⟩, step52973⟩, step52974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52975⟩, step52976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52977 : Forces 14 118 12 [1,3,0,7,0,0,5,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52978 : Forces 14 118 12 [1,3,11,7,0,0,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step52979 : Forces 14 118 12 [1,3,0,7,11,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step92393 : Forces 14 118 13 [1,3,0,7,0,11,5,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92394 : Forces 14 118 13 [1,3,12,7,0,11,5,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92395 : Forces 14 118 13 [1,3,0,7,12,11,5,9,0,10,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step92396 : Forces 14 118 13 [1,3,0,7,0,11,5,9,12,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135723 : Forces 14 118 14 [1,3,0,7,0,11,5,9,0,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step135724 : Forces 14 118 14 [1,3,13,7,0,11,5,9,0,10,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step135725 : Forces 14 118 14 [1,3,0,7,13,11,5,9,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135726 : Forces 14 118 14 [1,3,0,7,0,11,5,9,13,10,12,6,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step92397 : Forces 14 118 13 [1,3,0,7,0,11,5,9,0,10,12,6,2] [] Required := by
  refine splitGap ?_ step135723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135724⟩, True.intro⟩, step135725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52980 : Forces 14 118 12 [1,3,0,7,0,11,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step92393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92394⟩, True.intro⟩, step92395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92396⟩, True.intro⟩, step92397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92398 : Forces 14 118 13 [1,3,0,7,0,0,5,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step92399 : Forces 14 118 13 [1,3,12,7,0,0,5,9,11,10,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x6cd5a85ad24d11ca40a51852882942),(588,p 0x6cd5a889e3148),(589,p 0x6cb5a87962948)] ?_
  decide +kernel

theorem step92400 : Forces 14 118 13 [1,3,0,7,12,0,5,9,11,10,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92401 : Forces 14 118 13 [1,3,0,7,0,12,5,9,11,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step92402 : Forces 14 118 13 [1,3,0,7,0,0,5,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52981 : Forces 14 118 12 [1,3,0,7,0,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step92398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92399⟩, True.intro⟩, step92400⟩, step92401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92403 : Forces 14 118 13 [1,3,0,7,0,0,5,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step92404 : Forces 14 118 13 [1,3,12,7,0,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92405 : Forces 14 118 13 [1,3,0,7,12,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92406 : Forces 14 118 13 [1,3,0,7,0,12,5,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92407 : Forces 14 118 13 [1,3,0,7,0,0,5,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step52982 : Forces 14 118 12 [1,3,0,7,0,0,5,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step92403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92404⟩, True.intro⟩, step92405⟩, step92406⟩, True.intro⟩, True.intro⟩, step92407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28751 : Forces 14 118 11 [1,3,0,7,0,0,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step52977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52978⟩, True.intro⟩, step52979⟩, step52980⟩, True.intro⟩, True.intro⟩, step52981⟩, True.intro⟩, step52982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52983 : Forces 14 118 12 [1,3,0,7,0,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step52984 : Forces 14 118 12 [1,3,11,7,0,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step52985 : Forces 14 118 12 [1,3,0,7,11,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step52986 : Forces 14 118 12 [1,3,0,7,0,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step92408 : Forces 14 118 13 [1,3,0,7,0,0,5,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92409 : Forces 14 118 13 [1,3,12,7,0,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135727 : Forces 14 118 14 [1,3,0,7,12,0,5,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135728 : Forces 14 118 14 [1,3,13,7,12,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135729 : Forces 14 118 14 [1,3,0,7,12,13,5,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135730 : Forces 14 118 14 [1,3,0,7,12,0,5,9,11,13,10,6,2] [] Required := by
  refine priced 9999 [(370,p 0x4c831441882c518828c2),(371,p 0x4c831439882c518828c2),(370,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step92410 : Forces 14 118 13 [1,3,0,7,12,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step135727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135728⟩, True.intro⟩, True.intro⟩, step135729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135731 : Forces 14 118 14 [1,3,0,7,0,12,5,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135732 : Forces 14 118 14 [1,3,13,7,0,12,5,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135733 : Forces 14 118 14 [1,3,0,7,13,12,5,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135734 : Forces 14 118 14 [1,3,0,7,0,12,5,9,11,13,10,6,2] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step92411 : Forces 14 118 13 [1,3,0,7,0,12,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step135731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135732⟩, True.intro⟩, step135733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92412 : Forces 14 118 13 [1,3,0,7,0,0,5,9,11,12,10,6,2] [] Required := by
  refine priced 9999 [(444,p 0xaa641482c518828c2),(223,p 0x9a239482c518828c2),(666,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step52987 : Forces 14 118 12 [1,3,0,7,0,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step92408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92409⟩, True.intro⟩, step92410⟩, step92411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92413 : Forces 14 118 13 [1,3,0,7,0,0,5,9,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step92414 : Forces 14 118 13 [1,3,12,7,0,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135735 : Forces 14 118 14 [1,3,0,7,12,0,5,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135736 : Forces 14 118 14 [1,3,13,7,12,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135737 : Forces 14 118 14 [1,3,0,7,12,13,5,9,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135738 : Forces 14 118 14 [1,3,0,7,12,0,5,9,13,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step92415 : Forces 14 118 13 [1,3,0,7,12,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135736⟩, True.intro⟩, True.intro⟩, step135737⟩, True.intro⟩, True.intro⟩, step135738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135739 : Forces 14 118 14 [1,3,0,7,0,12,5,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step135740 : Forces 14 118 14 [1,3,13,7,0,12,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174338 : Forces 14 118 16 [1,3,0,7,13,12,5,9,0,11,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step174339 : Forces 14 118 16 [1,3,15,7,13,12,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174340 : Forces 14 118 16 [1,3,0,7,13,12,5,9,15,11,10,6,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step162324 : Forces 14 118 15 [1,3,0,7,13,12,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step174338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135741 : Forces 14 118 14 [1,3,0,7,13,12,5,9,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step162324
  decide +kernel

theorem step135742 : Forces 14 118 14 [1,3,0,7,0,12,5,9,13,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step92416 : Forces 14 118 13 [1,3,0,7,0,12,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135740⟩, True.intro⟩, step135741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92417 : Forces 14 118 13 [1,3,0,7,0,0,5,9,12,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step52988 : Forces 14 118 12 [1,3,0,7,0,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step92413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92414⟩, True.intro⟩, step92415⟩, step92416⟩, True.intro⟩, True.intro⟩, step92417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28752 : Forces 14 118 11 [1,3,0,7,0,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step52983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52984⟩, True.intro⟩, step52985⟩, step52986⟩, True.intro⟩, True.intro⟩, step52987⟩, step52988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15358 : Forces 14 118 10 [1,3,0,7,0,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28747⟩, True.intro⟩, step28748⟩, step28749⟩, True.intro⟩, True.intro⟩, step28750⟩, step28751⟩, step28752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28753 : Forces 14 118 11 [1,3,0,7,0,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28754 : Forces 14 118 11 [1,3,10,7,0,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0x6db35492a520e4d11ca40e51872883942),(1522,p 0xdae52924c941c7962948)] ?_
  decide +kernel

theorem step52989 : Forces 14 118 12 [1,3,0,7,10,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52990 : Forces 14 118 12 [1,3,11,7,10,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step52991 : Forces 14 118 12 [1,3,0,7,10,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step52992 : Forces 14 118 12 [1,3,0,7,10,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52993 : Forces 14 118 12 [1,3,0,7,10,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step52994 : Forces 14 118 12 [1,3,0,7,10,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step28755 : Forces 14 118 11 [1,3,0,7,10,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step52989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52990⟩, True.intro⟩, True.intro⟩, step52991⟩, True.intro⟩, step52992⟩, True.intro⟩, step52993⟩, step52994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52995 : Forces 14 118 12 [1,3,0,7,0,10,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52996 : Forces 14 118 12 [1,3,11,7,0,10,5,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step92418 : Forces 14 118 13 [1,3,0,7,11,10,5,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92419 : Forces 14 118 13 [1,3,12,7,11,10,5,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92420 : Forces 14 118 13 [1,3,0,7,11,10,5,12,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step92421 : Forces 14 118 13 [1,3,0,7,11,10,5,0,9,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step92422 : Forces 14 118 13 [1,3,0,7,11,10,5,0,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step52997 : Forces 14 118 12 [1,3,0,7,11,10,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92420⟩, True.intro⟩, step92421⟩, step92422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92423 : Forces 14 118 13 [1,3,0,7,0,10,5,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92424 : Forces 14 118 13 [1,3,12,7,0,10,5,11,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92425 : Forces 14 118 13 [1,3,0,7,12,10,5,11,9,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step92426 : Forces 14 118 13 [1,3,0,7,0,10,5,11,9,12,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92427 : Forces 14 118 13 [1,3,0,7,0,10,5,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step52998 : Forces 14 118 12 [1,3,0,7,0,10,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92424⟩, True.intro⟩, step92425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92426⟩, step92427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92428 : Forces 14 118 13 [1,3,0,7,0,10,5,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92429 : Forces 14 118 13 [1,3,12,7,0,10,5,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92430 : Forces 14 118 13 [1,3,0,7,12,10,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92431 : Forces 14 118 13 [1,3,0,7,0,10,5,12,9,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92432 : Forces 14 118 13 [1,3,0,7,0,10,5,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52999 : Forces 14 118 12 [1,3,0,7,0,10,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step92428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92429⟩, True.intro⟩, step92430⟩, True.intro⟩, True.intro⟩, step92431⟩, True.intro⟩, True.intro⟩, step92432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92433 : Forces 14 118 13 [1,3,0,7,0,10,5,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92434 : Forces 14 118 13 [1,3,12,7,0,10,5,0,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92435 : Forces 14 118 13 [1,3,0,7,12,10,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92436 : Forces 14 118 13 [1,3,0,7,0,10,5,12,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92437 : Forces 14 118 13 [1,3,0,7,0,10,5,0,9,12,11,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53000 : Forces 14 118 12 [1,3,0,7,0,10,5,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step92433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92434⟩, True.intro⟩, step92435⟩, True.intro⟩, True.intro⟩, step92436⟩, True.intro⟩, step92437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28756 : Forces 14 118 11 [1,3,0,7,0,10,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step52995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52996⟩, True.intro⟩, step52997⟩, True.intro⟩, True.intro⟩, step52998⟩, True.intro⟩, step52999⟩, step53000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53001 : Forces 14 118 12 [1,3,0,7,0,0,5,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53002 : Forces 14 118 12 [1,3,11,7,0,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92438 : Forces 14 118 13 [1,3,0,7,11,0,5,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92439 : Forces 14 118 13 [1,3,12,7,11,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step92440 : Forces 14 118 13 [1,3,0,7,11,12,5,10,9,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step92441 : Forces 14 118 13 [1,3,0,7,11,0,5,10,9,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92442 : Forces 14 118 13 [1,3,0,7,11,0,5,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step53003 : Forces 14 118 12 [1,3,0,7,11,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92439⟩, True.intro⟩, True.intro⟩, step92440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92441⟩, step92442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92443 : Forces 14 118 13 [1,3,0,7,0,11,5,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92444 : Forces 14 118 13 [1,3,12,7,0,11,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step92445 : Forces 14 118 13 [1,3,0,7,12,11,5,10,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92446 : Forces 14 118 13 [1,3,0,7,0,11,5,10,9,12,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step135743 : Forces 14 118 14 [1,3,0,7,0,11,5,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135744 : Forces 14 118 14 [1,3,13,7,0,11,5,10,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step135745 : Forces 14 118 14 [1,3,0,7,13,11,5,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135746 : Forces 14 118 14 [1,3,0,7,0,11,5,10,9,13,12,6,2] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step92447 : Forces 14 118 13 [1,3,0,7,0,11,5,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step135743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135744⟩, True.intro⟩, step135745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53004 : Forces 14 118 12 [1,3,0,7,0,11,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92444⟩, True.intro⟩, step92445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92446⟩, step92447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53005 : Forces 14 118 12 [1,3,0,7,0,0,5,10,9,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a49a239482c518828c2),(1,p 0xd9ab50b5a499e31482c418820c2)] ?_
  decide +kernel

theorem step53006 : Forces 14 118 12 [1,3,0,7,0,0,5,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28757 : Forces 14 118 11 [1,3,0,7,0,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53002⟩, True.intro⟩, step53003⟩, step53004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53005⟩, step53006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28758 : Forces 14 118 11 [1,3,0,7,0,0,5,0,9,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step53007 : Forces 14 118 12 [1,3,0,7,0,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53008 : Forces 14 118 12 [1,3,11,7,0,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step53009 : Forces 14 118 12 [1,3,0,7,11,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step53010 : Forces 14 118 12 [1,3,0,7,0,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53011 : Forces 14 118 12 [1,3,0,7,0,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step53012 : Forces 14 118 12 [1,3,0,7,0,0,5,0,9,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28759 : Forces 14 118 11 [1,3,0,7,0,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step53007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53008⟩, True.intro⟩, step53009⟩, step53010⟩, True.intro⟩, step53011⟩, True.intro⟩, step53012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15359 : Forces 14 118 10 [1,3,0,7,0,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28754⟩, True.intro⟩, step28755⟩, step28756⟩, True.intro⟩, step28757⟩, True.intro⟩, step28758⟩, step28759⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
