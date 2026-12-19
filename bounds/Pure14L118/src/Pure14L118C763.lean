import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37562 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37563 : Forces 14 118 11 [1,6,10,4,0,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step70720 : Forces 14 118 12 [1,6,0,4,10,0,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step70721 : Forces 14 118 12 [1,6,11,4,10,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step70722 : Forces 14 118 12 [1,6,0,4,10,11,0,8,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117367 : Forces 14 118 13 [1,6,0,4,10,0,11,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117368 : Forces 14 118 13 [1,6,12,4,10,0,11,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117369 : Forces 14 118 13 [1,6,0,4,10,12,11,8,9,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db35491aa40a51c528c3c618830c2),(1,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step117370 : Forces 14 118 13 [1,6,0,4,10,0,11,8,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117371 : Forces 14 118 13 [1,6,0,4,10,0,11,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70723 : Forces 14 118 12 [1,6,0,4,10,0,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117368⟩, True.intro⟩, True.intro⟩, step117369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117370⟩, step117371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70724 : Forces 14 118 12 [1,6,0,4,10,0,0,8,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step70725 : Forces 14 118 12 [1,6,0,4,10,0,0,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37564 : Forces 14 118 11 [1,6,0,4,10,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70721⟩, True.intro⟩, True.intro⟩, step70722⟩, step70723⟩, True.intro⟩, True.intro⟩, step70724⟩, step70725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70726 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70727 : Forces 14 118 12 [1,6,11,4,0,10,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step70728 : Forces 14 118 12 [1,6,0,4,11,10,0,8,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117372 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117373 : Forces 14 118 13 [1,6,12,4,0,10,11,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117374 : Forces 14 118 13 [1,6,0,4,12,10,11,8,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117375 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117376 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70729 : Forces 14 118 12 [1,6,0,4,0,10,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117373⟩, True.intro⟩, step117374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117375⟩, step117376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117377 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117378 : Forces 14 118 13 [1,6,12,4,0,10,0,8,9,11,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a4a9273111ca40c51862883142),(4,p 0x1b356a2641cc3462902946)] ?_
  decide +kernel

theorem step117379 : Forces 14 118 13 [1,6,0,4,12,10,0,8,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step117380 : Forces 14 118 13 [1,6,0,4,0,10,12,8,9,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117381 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70730 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step117377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117378⟩, True.intro⟩, step117379⟩, True.intro⟩, step117380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117382 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117383 : Forces 14 118 13 [1,6,12,4,0,10,0,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117384 : Forces 14 118 13 [1,6,0,4,12,10,0,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152314 : Forces 14 118 14 [1,6,0,4,0,10,12,8,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152315 : Forces 14 118 14 [1,6,13,4,0,10,12,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152316 : Forces 14 118 14 [1,6,0,4,13,10,12,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152317 : Forces 14 118 14 [1,6,0,4,0,10,12,8,9,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117385 : Forces 14 118 13 [1,6,0,4,0,10,12,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152315⟩, True.intro⟩, step152316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117386 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70731 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117383⟩, True.intro⟩, step117384⟩, True.intro⟩, step117385⟩, True.intro⟩, True.intro⟩, step117386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37565 : Forces 14 118 11 [1,6,0,4,0,10,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70727⟩, True.intro⟩, step70728⟩, True.intro⟩, step70729⟩, True.intro⟩, True.intro⟩, step70730⟩, step70731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70732 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70733 : Forces 14 118 12 [1,6,11,4,0,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step117387 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117388 : Forces 14 118 13 [1,6,12,4,11,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step117389 : Forces 14 118 13 [1,6,0,4,11,12,10,8,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117390 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117391 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70734 : Forces 14 118 12 [1,6,0,4,11,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117388⟩, True.intro⟩, True.intro⟩, step117389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117390⟩, step117391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117392 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117393 : Forces 14 118 13 [1,6,12,4,0,11,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117394 : Forces 14 118 13 [1,6,0,4,12,11,10,8,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117395 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117396 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70735 : Forces 14 118 12 [1,6,0,4,0,11,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117393⟩, True.intro⟩, step117394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117395⟩, step117396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117397 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117398 : Forces 14 118 13 [1,6,12,4,0,0,10,8,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117399 : Forces 14 118 13 [1,6,0,4,12,0,10,8,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152318 : Forces 14 118 14 [1,6,0,4,0,12,10,8,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152319 : Forces 14 118 14 [1,6,13,4,0,12,10,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152320 : Forces 14 118 14 [1,6,0,4,13,12,10,8,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152321 : Forces 14 118 14 [1,6,0,4,0,12,10,8,9,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117400 : Forces 14 118 13 [1,6,0,4,0,12,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152319⟩, True.intro⟩, step152320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117401 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70736 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step117397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117398⟩, True.intro⟩, step117399⟩, step117400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117402 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117403 : Forces 14 118 13 [1,6,12,4,0,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117404 : Forces 14 118 13 [1,6,0,4,12,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152322 : Forces 14 118 14 [1,6,0,4,0,12,10,8,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152323 : Forces 14 118 14 [1,6,13,4,0,12,10,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152324 : Forces 14 118 14 [1,6,0,4,13,12,10,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152325 : Forces 14 118 14 [1,6,0,4,0,12,10,8,9,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117405 : Forces 14 118 13 [1,6,0,4,0,12,10,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152323⟩, True.intro⟩, step152324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117406 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70737 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117403⟩, True.intro⟩, step117404⟩, step117405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37566 : Forces 14 118 11 [1,6,0,4,0,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70733⟩, True.intro⟩, step70734⟩, step70735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70736⟩, step70737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70738 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step70739 : Forces 14 118 12 [1,6,11,4,0,0,0,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step70740 : Forces 14 118 12 [1,6,0,4,11,0,0,8,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step117407 : Forces 14 118 13 [1,6,0,4,0,11,0,8,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117408 : Forces 14 118 13 [1,6,12,4,0,11,0,8,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117409 : Forces 14 118 13 [1,6,0,4,12,11,0,8,9,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step152326 : Forces 14 118 14 [1,6,0,4,0,11,12,8,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152327 : Forces 14 118 14 [1,6,13,4,0,11,12,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152328 : Forces 14 118 14 [1,6,0,4,13,11,12,8,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152329 : Forces 14 118 14 [1,6,0,4,0,11,12,8,9,10,13,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step117410 : Forces 14 118 13 [1,6,0,4,0,11,12,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152327⟩, True.intro⟩, step152328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117411 : Forces 14 118 13 [1,6,0,4,0,11,0,8,9,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70741 : Forces 14 118 12 [1,6,0,4,0,11,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step117407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117408⟩, True.intro⟩, step117409⟩, True.intro⟩, step117410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70742 : Forces 14 118 12 [1,6,0,4,0,0,11,8,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step70743 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37567 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step70738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70739⟩, True.intro⟩, step70740⟩, step70741⟩, step70742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70744 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step70745 : Forces 14 118 12 [1,6,11,4,0,0,0,8,9,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70746 : Forces 14 118 12 [1,6,0,4,11,0,0,8,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117412 : Forces 14 118 13 [1,6,0,4,0,11,0,8,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117413 : Forces 14 118 13 [1,6,12,4,0,11,0,8,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229482641cc3462902946),(1,p 0x16a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step169469 : Forces 14 118 15 [1,6,0,4,12,11,0,8,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step169470 : Forces 14 118 15 [1,6,14,4,12,11,0,8,9,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186596 : Forces 14 118 19 [1,6,0,4,12,11,14,8,9,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186597 : Forces 14 118 19 [1,6,18,4,12,11,14,8,9,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step186598 : Forces 14 118 19 [1,6,0,4,12,11,14,8,9,18,10,3,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step185854 : Forces 14 118 18 [1,6,0,4,12,11,14,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183784 : Forces 14 118 17 [1,6,0,4,12,11,14,8,9,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step185854
  decide +kernel

theorem step178499 : Forces 14 118 16 [1,6,0,4,12,11,14,8,9,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183784
  decide +kernel

theorem step169471 : Forces 14 118 15 [1,6,0,4,12,11,14,8,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178499
  decide +kernel

theorem step169472 : Forces 14 118 15 [1,6,0,4,12,11,0,8,9,14,10,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step152330 : Forces 14 118 14 [1,6,0,4,12,11,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169471⟩, True.intro⟩, True.intro⟩, step169472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117414 : Forces 14 118 13 [1,6,0,4,12,11,0,8,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152330
  decide +kernel

theorem step169473 : Forces 14 118 15 [1,6,0,4,0,11,12,8,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169474 : Forces 14 118 15 [1,6,14,4,0,11,12,8,9,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169475 : Forces 14 118 15 [1,6,0,4,14,11,12,8,9,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step169476 : Forces 14 118 15 [1,6,0,4,0,11,12,8,9,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152331 : Forces 14 118 14 [1,6,0,4,0,11,12,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169474⟩, True.intro⟩, step169475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117415 : Forces 14 118 13 [1,6,0,4,0,11,12,8,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152331
  decide +kernel

theorem step117416 : Forces 14 118 13 [1,6,0,4,0,11,0,8,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70747 : Forces 14 118 12 [1,6,0,4,0,11,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117413⟩, True.intro⟩, step117414⟩, True.intro⟩, step117415⟩, True.intro⟩, True.intro⟩, step117416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117417 : Forces 14 118 13 [1,6,0,4,0,0,11,8,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117418 : Forces 14 118 13 [1,6,12,4,0,0,11,8,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117419 : Forces 14 118 13 [1,6,0,4,12,0,11,8,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step169477 : Forces 14 118 15 [1,6,0,4,0,12,11,8,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169478 : Forces 14 118 15 [1,6,14,4,0,12,11,8,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step183785 : Forces 14 118 17 [1,6,0,4,14,12,11,8,9,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183786 : Forces 14 118 17 [1,6,16,4,14,12,11,8,9,0,10,3,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step183787 : Forces 14 118 17 [1,6,0,4,14,12,11,8,9,16,10,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step178500 : Forces 14 118 16 [1,6,0,4,14,12,11,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step183785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169479 : Forces 14 118 15 [1,6,0,4,14,12,11,8,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178500
  decide +kernel

theorem step169480 : Forces 14 118 15 [1,6,0,4,0,12,11,8,9,14,10,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152332 : Forces 14 118 14 [1,6,0,4,0,12,11,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169478⟩, True.intro⟩, step169479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117420 : Forces 14 118 13 [1,6,0,4,0,12,11,8,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152332
  decide +kernel

theorem step117421 : Forces 14 118 13 [1,6,0,4,0,0,11,8,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70748 : Forces 14 118 12 [1,6,0,4,0,0,11,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117418⟩, True.intro⟩, step117419⟩, step117420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70749 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37568 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step70744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70745⟩, True.intro⟩, step70746⟩, step70747⟩, step70748⟩, True.intro⟩, True.intro⟩, step70749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20270 : Forces 14 118 10 [1,6,0,4,0,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37563⟩, True.intro⟩, step37564⟩, step37565⟩, step37566⟩, True.intro⟩, True.intro⟩, step37567⟩, step37568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37569 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step37570 : Forces 14 118 11 [1,6,10,4,0,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(357,p 0x1b356a2a52504d13c62902946),(357,p 0x1b356a2a52504d13462902946),(1072,p 0x1b2d6a2a52504d13462902946),(357,p 0xd96b5152528226962948)] ?_
  decide +kernel

theorem step37571 : Forces 14 118 11 [1,6,0,4,10,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step70750 : Forces 14 118 12 [1,6,0,4,0,10,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70751 : Forces 14 118 12 [1,6,11,4,0,10,0,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70752 : Forces 14 118 12 [1,6,0,4,11,10,0,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step117422 : Forces 14 118 13 [1,6,0,4,0,10,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117423 : Forces 14 118 13 [1,6,12,4,0,10,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117424 : Forces 14 118 13 [1,6,0,4,12,10,11,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117425 : Forces 14 118 13 [1,6,0,4,0,10,11,8,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117426 : Forces 14 118 13 [1,6,0,4,0,10,11,8,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70753 : Forces 14 118 12 [1,6,0,4,0,10,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117423⟩, True.intro⟩, step117424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117425⟩, True.intro⟩, step117426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117427 : Forces 14 118 13 [1,6,0,4,0,10,0,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117428 : Forces 14 118 13 [1,6,12,4,0,10,0,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117429 : Forces 14 118 13 [1,6,0,4,12,10,0,8,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step117430 : Forces 14 118 13 [1,6,0,4,0,10,12,8,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117431 : Forces 14 118 13 [1,6,0,4,0,10,0,8,11,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70754 : Forces 14 118 12 [1,6,0,4,0,10,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step117427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117428⟩, True.intro⟩, step117429⟩, True.intro⟩, step117430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70755 : Forces 14 118 12 [1,6,0,4,0,10,0,8,0,9,11,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37572 : Forces 14 118 11 [1,6,0,4,0,10,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70751⟩, True.intro⟩, step70752⟩, True.intro⟩, step70753⟩, True.intro⟩, step70754⟩, True.intro⟩, step70755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70756 : Forces 14 118 12 [1,6,0,4,0,0,10,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70757 : Forces 14 118 12 [1,6,11,4,0,0,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70758 : Forces 14 118 12 [1,6,0,4,11,0,10,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(385,p 0x366ad46cb4a0524e4c8314418834518828c2),(384,p 0x366ad46ca4a0524e44831439882c518828c2),(385,p 0x366ad45ca4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117432 : Forces 14 118 13 [1,6,0,4,0,11,10,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117433 : Forces 14 118 13 [1,6,12,4,0,11,10,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117434 : Forces 14 118 13 [1,6,0,4,12,11,10,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117435 : Forces 14 118 13 [1,6,0,4,0,11,10,8,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117436 : Forces 14 118 13 [1,6,0,4,0,11,10,8,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70759 : Forces 14 118 12 [1,6,0,4,0,11,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117433⟩, True.intro⟩, step117434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117435⟩, True.intro⟩, step117436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117437 : Forces 14 118 13 [1,6,0,4,0,0,10,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step117438 : Forces 14 118 13 [1,6,12,4,0,0,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117439 : Forces 14 118 13 [1,6,0,4,12,0,10,8,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152333 : Forces 14 118 14 [1,6,0,4,0,12,10,8,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152334 : Forces 14 118 14 [1,6,13,4,0,12,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152335 : Forces 14 118 14 [1,6,0,4,13,12,10,8,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step152336 : Forces 14 118 14 [1,6,0,4,0,12,10,8,11,9,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117440 : Forces 14 118 13 [1,6,0,4,0,12,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152334⟩, True.intro⟩, step152335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117441 : Forces 14 118 13 [1,6,0,4,0,0,10,8,11,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70760 : Forces 14 118 12 [1,6,0,4,0,0,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step117437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117438⟩, True.intro⟩, step117439⟩, step117440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70761 : Forces 14 118 12 [1,6,0,4,0,0,10,8,0,9,11,3,2] [] Required := by
  refine priced 9997 [(333,p 0xd9a940a49c9a2414834518828c2),(667,p 0xb94940949c89e31482c418820c2),(333,p 0xa94940949c89e314824418820c2),(334,p 0x1a294a)] ?_
  decide +kernel

theorem step37573 : Forces 14 118 11 [1,6,0,4,0,0,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70757⟩, True.intro⟩, step70758⟩, step70759⟩, True.intro⟩, True.intro⟩, step70760⟩, True.intro⟩, step70761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70762 : Forces 14 118 12 [1,6,0,4,0,0,0,8,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step70763 : Forces 14 118 12 [1,6,11,4,0,0,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70764 : Forces 14 118 12 [1,6,0,4,11,0,0,8,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step117442 : Forces 14 118 13 [1,6,0,4,0,11,0,8,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117443 : Forces 14 118 13 [1,6,12,4,0,11,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117444 : Forces 14 118 13 [1,6,0,4,12,11,0,8,10,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step152337 : Forces 14 118 14 [1,6,0,4,0,11,12,8,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152338 : Forces 14 118 14 [1,6,13,4,0,11,12,8,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152339 : Forces 14 118 14 [1,6,0,4,13,11,12,8,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step152340 : Forces 14 118 14 [1,6,0,4,0,11,12,8,10,9,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step117445 : Forces 14 118 13 [1,6,0,4,0,11,12,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152338⟩, True.intro⟩, step152339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117446 : Forces 14 118 13 [1,6,0,4,0,11,0,8,10,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70765 : Forces 14 118 12 [1,6,0,4,0,11,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step117442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117443⟩, True.intro⟩, step117444⟩, True.intro⟩, step117445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70766 : Forces 14 118 12 [1,6,0,4,0,0,11,8,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step70767 : Forces 14 118 12 [1,6,0,4,0,0,0,8,10,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37574 : Forces 14 118 11 [1,6,0,4,0,0,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step70762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70763⟩, True.intro⟩, step70764⟩, step70765⟩, step70766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37575 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,9,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b35282a9a2414834518828c2),(790,p 0x1529282289a314824418820c2),(263,p 0x79a294a),(263,p 0x739c294a)] ?_
  decide +kernel

theorem step20271 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37570⟩, True.intro⟩, step37571⟩, step37572⟩, step37573⟩, True.intro⟩, step37574⟩, True.intro⟩, step37575⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
