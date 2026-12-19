import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13598 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13599 : Forces 14 118 10 [1,6,9,8,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step26172 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step26173 : Forces 14 118 11 [1,6,10,8,9,0,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step26174 : Forces 14 118 11 [1,6,0,8,9,10,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(233,p 0x6db35492ea92730939441c834618830c2),(465,p 0x6db35492ea92730839439c834518828c2),(232,p 0x6db35492a992730839439c834518828c2),(233,p 0xd94a5133c739818c6)] ?_
  decide +kernel

theorem step48359 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step48360 : Forces 14 118 12 [1,6,11,8,9,0,10,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48361 : Forces 14 118 12 [1,6,0,8,9,11,10,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step86530 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86531 : Forces 14 118 13 [1,6,12,8,9,0,10,11,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step86532 : Forces 14 118 13 [1,6,0,8,9,12,10,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86533 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86534 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step48362 : Forces 14 118 12 [1,6,0,8,9,0,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86531⟩, True.intro⟩, True.intro⟩, step86532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86533⟩, step86534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48363 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step48364 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,0,11,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1b35492e520e4c8314398834518828c2),(238,p 0x1b35492a4a0e4c8314398834518828c2),(477,p 0x12840631818c6)] ?_
  decide +kernel

theorem step26175 : Forces 14 118 11 [1,6,0,8,9,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48360⟩, True.intro⟩, True.intro⟩, step48361⟩, True.intro⟩, step48362⟩, True.intro⟩, step48363⟩, step48364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48365 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step48366 : Forces 14 118 12 [1,6,11,8,9,0,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48367 : Forces 14 118 12 [1,6,0,8,9,11,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48368 : Forces 14 118 12 [1,6,0,8,9,0,11,10,4,0,0,2,3] [] Required := by
  refine priced 9997 [(339,p 0x36d9aa48b520528e4c9314398834518828c2),(508,p 0x36d9aa48b520528e4c8314398834518828c2),(339,p 0x6d529491e318a24318818c2),(170,p 0x1ab58631818c6)] ?_
  decide +kernel

theorem step48369 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step48370 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b354916a4154c8314398834518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step26176 : Forces 14 118 11 [1,6,0,8,9,0,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48366⟩, True.intro⟩, True.intro⟩, step48367⟩, step48368⟩, True.intro⟩, True.intro⟩, step48369⟩, step48370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26177 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step26178 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,0,10,2,3] [] Required := by
  refine priced 9998 [(714,p 0x366a925d54c8314398834518828c2),(238,p 0x366a925534c8314398834518828c2),(477,p 0x133c631818c6)] ?_
  decide +kernel

theorem step13600 : Forces 14 118 10 [1,6,0,8,9,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26173⟩, True.intro⟩, True.intro⟩, step26174⟩, step26175⟩, step26176⟩, True.intro⟩, step26177⟩, step26178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26179 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26180 : Forces 14 118 11 [1,6,10,8,0,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(549,p 0x6db35492ea9273111ca40c51852882942),(110,p 0x6db35492a992730f1ca40c51852882942),(110,p 0x1b6cd524aa649cc3c62902946),(110,p 0x1b6cc524aa649cc3462902946),(550,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step26181 : Forces 14 118 11 [1,6,0,8,10,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48371 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48372 : Forces 14 118 12 [1,6,11,8,0,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step48373 : Forces 14 118 12 [1,6,0,8,11,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step86535 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86536 : Forces 14 118 13 [1,6,12,8,0,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step86537 : Forces 14 118 13 [1,6,0,8,12,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86538 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132747 : Forces 14 118 14 [1,6,0,8,0,9,10,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132748 : Forces 14 118 14 [1,6,13,8,0,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step132749 : Forces 14 118 14 [1,6,0,8,13,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step132750 : Forces 14 118 14 [1,6,0,8,0,9,10,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86539 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132748⟩, True.intro⟩, step132749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48374 : Forces 14 118 12 [1,6,0,8,0,9,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86536⟩, True.intro⟩, step86537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86538⟩, step86539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48375 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86540 : Forces 14 118 13 [1,6,0,8,0,9,10,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86541 : Forces 14 118 13 [1,6,12,8,0,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step160558 : Forces 14 118 15 [1,6,0,8,12,9,10,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160559 : Forces 14 118 15 [1,6,14,8,12,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step173683 : Forces 14 118 16 [1,6,0,8,12,9,10,14,4,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173684 : Forces 14 118 16 [1,6,15,8,12,9,10,14,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step173685 : Forces 14 118 16 [1,6,0,8,12,9,10,14,4,15,11,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step160560 : Forces 14 118 15 [1,6,0,8,12,9,10,14,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step173683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160561 : Forces 14 118 15 [1,6,0,8,12,9,10,0,4,14,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step132751 : Forces 14 118 14 [1,6,0,8,12,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160560⟩, True.intro⟩, step160561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86542 : Forces 14 118 13 [1,6,0,8,12,9,10,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132751
  decide +kernel

theorem step86543 : Forces 14 118 13 [1,6,0,8,0,9,10,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86544 : Forces 14 118 13 [1,6,0,8,0,9,10,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48376 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86541⟩, True.intro⟩, step86542⟩, True.intro⟩, True.intro⟩, step86543⟩, True.intro⟩, step86544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26182 : Forces 14 118 11 [1,6,0,8,0,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48372⟩, True.intro⟩, step48373⟩, True.intro⟩, True.intro⟩, step48374⟩, True.intro⟩, step48375⟩, step48376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48377 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48378 : Forces 14 118 12 [1,6,11,8,0,9,0,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa48a520a92730f18a40c51852882942),(834,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step48379 : Forces 14 118 12 [1,6,0,8,11,9,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86545 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86546 : Forces 14 118 13 [1,6,12,8,0,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86547 : Forces 14 118 13 [1,6,0,8,12,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86548 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86549 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48380 : Forces 14 118 12 [1,6,0,8,0,9,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86546⟩, True.intro⟩, step86547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86548⟩, step86549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48381 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48382 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,0,11,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26183 : Forces 14 118 11 [1,6,0,8,0,9,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48378⟩, True.intro⟩, step48379⟩, True.intro⟩, step48380⟩, True.intro⟩, True.intro⟩, step48381⟩, step48382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26184 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step48383 : Forces 14 118 12 [1,6,0,8,0,9,0,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step48384 : Forces 14 118 12 [1,6,11,8,0,9,0,0,4,0,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step48385 : Forces 14 118 12 [1,6,0,8,11,9,0,0,4,0,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b354932992730839439c834518828c2),(1,p 0x1b35492a992730739439c834518828c2),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step48386 : Forces 14 118 12 [1,6,0,8,0,9,11,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step48387 : Forces 14 118 12 [1,6,0,8,0,9,0,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48388 : Forces 14 118 12 [1,6,0,8,0,9,0,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26185 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48384⟩, True.intro⟩, step48385⟩, True.intro⟩, step48386⟩, step48387⟩, True.intro⟩, step48388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13601 : Forces 14 118 10 [1,6,0,8,0,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26180⟩, True.intro⟩, step26181⟩, True.intro⟩, step26182⟩, step26183⟩, True.intro⟩, step26184⟩, step26185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26186 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26187 : Forces 14 118 11 [1,6,10,8,0,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf18a40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step48389 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step48390 : Forces 14 118 12 [1,6,11,8,10,0,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step48391 : Forces 14 118 12 [1,6,0,8,10,11,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86550 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86551 : Forces 14 118 13 [1,6,12,8,10,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step86552 : Forces 14 118 13 [1,6,0,8,10,12,9,11,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step86553 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step132752 : Forces 14 118 14 [1,6,0,8,10,0,9,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step132753 : Forces 14 118 14 [1,6,13,8,10,0,9,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step132754 : Forces 14 118 14 [1,6,0,8,10,13,9,11,4,0,12,2,3] [] Required := by
  refine priced 9998 [(833,p 0xd9aa48b520528e34518828c2),(417,p 0x2a529224318818c2)] ?_
  decide +kernel

theorem step132755 : Forces 14 118 14 [1,6,0,8,10,0,9,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86554 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132753⟩, True.intro⟩, True.intro⟩, step132754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48392 : Forces 14 118 12 [1,6,0,8,10,0,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86551⟩, True.intro⟩, True.intro⟩, step86552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86553⟩, step86554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48393 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step86555 : Forces 14 118 13 [1,6,0,8,10,0,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86556 : Forces 14 118 13 [1,6,12,8,10,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86557 : Forces 14 118 13 [1,6,0,8,10,12,9,0,4,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step86558 : Forces 14 118 13 [1,6,0,8,10,0,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86559 : Forces 14 118 13 [1,6,0,8,10,0,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48394 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86556⟩, True.intro⟩, True.intro⟩, step86557⟩, True.intro⟩, step86558⟩, True.intro⟩, step86559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26188 : Forces 14 118 11 [1,6,0,8,10,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48390⟩, True.intro⟩, True.intro⟩, step48391⟩, True.intro⟩, step48392⟩, True.intro⟩, step48393⟩, step48394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48395 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48396 : Forces 14 118 12 [1,6,11,8,0,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step48397 : Forces 14 118 12 [1,6,0,8,11,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step86560 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86561 : Forces 14 118 13 [1,6,12,8,0,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step86562 : Forces 14 118 13 [1,6,0,8,12,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step86563 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132756 : Forces 14 118 14 [1,6,0,8,0,10,9,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132757 : Forces 14 118 14 [1,6,13,8,0,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step180693 : Forces 14 118 17 [1,6,0,8,13,10,9,11,4,0,12,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180694 : Forces 14 118 17 [1,6,16,8,13,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step180695 : Forces 14 118 17 [1,6,0,8,13,10,9,11,4,16,12,2,3] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step173686 : Forces 14 118 16 [1,6,0,8,13,10,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step180693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160562 : Forces 14 118 15 [1,6,0,8,13,10,9,11,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step173686
  decide +kernel

theorem step132758 : Forces 14 118 14 [1,6,0,8,13,10,9,11,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160562
  decide +kernel

theorem step132759 : Forces 14 118 14 [1,6,0,8,0,10,9,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86564 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132757⟩, True.intro⟩, step132758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48398 : Forces 14 118 12 [1,6,0,8,0,10,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86561⟩, True.intro⟩, step86562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86563⟩, step86564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48399 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86565 : Forces 14 118 13 [1,6,0,8,0,10,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86566 : Forces 14 118 13 [1,6,12,8,0,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step160563 : Forces 14 118 15 [1,6,0,8,12,10,9,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160564 : Forces 14 118 15 [1,6,14,8,12,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step173687 : Forces 14 118 16 [1,6,0,8,12,10,9,14,4,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173688 : Forces 14 118 16 [1,6,15,8,12,10,9,14,4,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step173689 : Forces 14 118 16 [1,6,0,8,12,10,9,14,4,15,11,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step160565 : Forces 14 118 15 [1,6,0,8,12,10,9,14,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step173687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160566 : Forces 14 118 15 [1,6,0,8,12,10,9,0,4,14,11,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step132760 : Forces 14 118 14 [1,6,0,8,12,10,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160565⟩, True.intro⟩, step160566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86567 : Forces 14 118 13 [1,6,0,8,12,10,9,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132760
  decide +kernel

theorem step86568 : Forces 14 118 13 [1,6,0,8,0,10,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86569 : Forces 14 118 13 [1,6,0,8,0,10,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48400 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86566⟩, True.intro⟩, step86567⟩, True.intro⟩, True.intro⟩, step86568⟩, True.intro⟩, step86569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26189 : Forces 14 118 11 [1,6,0,8,0,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48396⟩, True.intro⟩, step48397⟩, True.intro⟩, True.intro⟩, step48398⟩, True.intro⟩, step48399⟩, step48400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48401 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step48402 : Forces 14 118 12 [1,6,11,8,0,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step48403 : Forces 14 118 12 [1,6,0,8,11,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step86570 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86571 : Forces 14 118 13 [1,6,12,8,0,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step86572 : Forces 14 118 13 [1,6,0,8,12,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step86573 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86574 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48404 : Forces 14 118 12 [1,6,0,8,0,11,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86571⟩, True.intro⟩, step86572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86573⟩, step86574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48405 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,11,0,2,3] [] Required := by
  refine priced 9999 [(76,p 0x1b356a1ab48c5a09a6394834618830c2),(382,p 0x1b356a1ab48b5a09a6394834518828c2),(76,p 0xd9ab50d5a499e394834518828c2),(229,p 0xd9ab50d5a499e31482c418820c2),(153,p 0xd9ab50c5a499e31482c418820c2),(382,p 0xd5ac79a294824318818c2),(76,p 0x356b1e314a24318818c2),(76,p 0x318c)] ?_
  decide +kernel

theorem step48406 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,0,11,2,3] [] Required := by
  refine priced 10002 [(423,p 0x1b35491aa40a51c9a639482c518828c2),(422,p 0x1b354914a40a51c99e31482c418820c2),(141,p 0x54a52479a294824418820c2),(2394,p 0x34529418c6)] ?_
  decide +kernel

theorem step26190 : Forces 14 118 11 [1,6,0,8,0,0,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48402⟩, True.intro⟩, step48403⟩, step48404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48405⟩, step48406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26191 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step48407 : Forces 14 118 12 [1,6,0,8,0,0,9,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step48408 : Forces 14 118 12 [1,6,11,8,0,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(690,p 0x1b35492a4a0e4cf1ca40c51852882942),(344,p 0x2e52924c941c79a2948),(690,p 0x2e52924c941c7962948),(345,p 0x2a52924c841c7962948)] ?_
  decide +kernel

theorem step48409 : Forces 14 118 12 [1,6,0,8,11,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 10003 [(263,p 0x1b35492e520e4c831439882c518828c2),(790,p 0x1b35492a4a0e4c731439882c518828c2),(526,p 0x12840631818c6),(789,p 0x8420318c)] ?_
  decide +kernel

theorem step48410 : Forces 14 118 12 [1,6,0,8,0,11,9,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step48411 : Forces 14 118 12 [1,6,0,8,0,0,9,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48412 : Forces 14 118 12 [1,6,0,8,0,0,9,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26192 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48408⟩, True.intro⟩, step48409⟩, step48410⟩, True.intro⟩, step48411⟩, True.intro⟩, step48412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13602 : Forces 14 118 10 [1,6,0,8,0,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26187⟩, True.intro⟩, step26188⟩, step26189⟩, True.intro⟩, step26190⟩, True.intro⟩, step26191⟩, step26192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26193 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26194 : Forces 14 118 11 [1,6,10,8,0,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26195 : Forces 14 118 11 [1,6,0,8,10,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 10001 [(130,p 0x6db35491aa4154c9314418834618830c2),(629,p 0x6db354918a4154c9314398834518828c2),(22,p 0x6db354914a4134c7314318834518828c2),(282,p 0x1b54a52499e318a24418820c2),(239,p 0x62d63c631818c6)] ?_
  decide +kernel

theorem step48413 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48414 : Forces 14 118 12 [1,6,11,8,0,10,0,9,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa48a520a92730f18a40c51852882942),(834,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step48415 : Forces 14 118 12 [1,6,0,8,11,10,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86575 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86576 : Forces 14 118 13 [1,6,12,8,0,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step86577 : Forces 14 118 13 [1,6,0,8,12,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step86578 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step173690 : Forces 14 118 16 [1,6,0,8,0,10,11,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173691 : Forces 14 118 16 [1,6,15,8,0,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step180696 : Forces 14 118 17 [1,6,0,8,15,10,11,9,4,0,12,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180697 : Forces 14 118 17 [1,6,16,8,15,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step180698 : Forces 14 118 17 [1,6,0,8,15,10,11,9,4,16,12,2,3] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step173692 : Forces 14 118 16 [1,6,0,8,15,10,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step180696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173693 : Forces 14 118 16 [1,6,0,8,0,10,11,9,4,15,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step160567 : Forces 14 118 15 [1,6,0,8,0,10,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173691⟩, True.intro⟩, step173692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132761 : Forces 14 118 14 [1,6,0,8,0,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160567
  decide +kernel

theorem step86579 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132761
  decide +kernel

theorem step48416 : Forces 14 118 12 [1,6,0,8,0,10,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86576⟩, True.intro⟩, step86577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86578⟩, step86579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48417 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48418 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26196 : Forces 14 118 11 [1,6,0,8,0,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48414⟩, True.intro⟩, step48415⟩, True.intro⟩, step48416⟩, True.intro⟩, True.intro⟩, step48417⟩, step48418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48419 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step48420 : Forces 14 118 12 [1,6,11,8,0,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step48421 : Forces 14 118 12 [1,6,0,8,11,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step86580 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86581 : Forces 14 118 13 [1,6,12,8,0,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step86582 : Forces 14 118 13 [1,6,0,8,12,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step86583 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step173694 : Forces 14 118 16 [1,6,0,8,0,11,10,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173695 : Forces 14 118 16 [1,6,15,8,0,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step173696 : Forces 14 118 16 [1,6,0,8,15,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step173697 : Forces 14 118 16 [1,6,0,8,0,11,10,9,4,15,12,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step160568 : Forces 14 118 15 [1,6,0,8,0,11,10,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173695⟩, True.intro⟩, step173696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132762 : Forces 14 118 14 [1,6,0,8,0,11,10,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160568
  decide +kernel

theorem step86584 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132762
  decide +kernel

theorem step48422 : Forces 14 118 12 [1,6,0,8,0,11,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86581⟩, True.intro⟩, step86582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86583⟩, step86584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48423 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,11,0,2,3] [] Required := by
  refine priced 9999 [(76,p 0x1b356a1ab48c5a09a6394834618830c2),(382,p 0x1b356a1ab48b5a09a6394834518828c2),(76,p 0xd9ab50d5a499e394834518828c2),(229,p 0xd9ab50d5a499e31482c418820c2),(153,p 0xd9ab50c5a499e31482c418820c2),(382,p 0xd5ac79a294824318818c2),(76,p 0x356b1e314a24318818c2),(76,p 0x318c)] ?_
  decide +kernel

theorem step48424 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26197 : Forces 14 118 11 [1,6,0,8,0,0,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48420⟩, True.intro⟩, step48421⟩, step48422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48423⟩, step48424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26198 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step26199 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,0,10,2,3] [] Required := by
  refine priced 9998 [(417,p 0x366a9231482a9a239482c518828c2),(416,p 0x366a9231482a99e31482c518828c2),(2500,p 0xf34529418c6)] ?_
  decide +kernel

theorem step13603 : Forces 14 118 10 [1,6,0,8,0,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26194⟩, True.intro⟩, step26195⟩, step26196⟩, step26197⟩, True.intro⟩, True.intro⟩, step26198⟩, step26199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13604 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0xd9ab50d5a4baaaa2394834518828c2),(513,p 0xd9ab50d5a4baa9a2394834518828c2),(257,p 0xd9ab50d5a4aaa99e31482c418820c2)] ?_
  decide +kernel

theorem step13605 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 10005 [(152,p 0x6cd524caa9a6394834518828c2),(606,p 0x6cd524aa699e39482c518828c2),(303,p 0x6cd524aa699e31482c418820c2),(909,p 0x4cf34529418c6),(454,p 0x1e318c)] ?_
  decide +kernel

theorem step6448 : Forces 14 118 9 [1,6,0,8,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13599⟩, True.intro⟩, step13600⟩, step13601⟩, step13602⟩, step13603⟩, True.intro⟩, step13604⟩, step13605⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
