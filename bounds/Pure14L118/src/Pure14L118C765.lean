import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37597 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37598 : Forces 14 118 11 [1,6,10,4,0,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step70810 : Forces 14 118 12 [1,6,0,4,10,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step70811 : Forces 14 118 12 [1,6,11,4,10,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70812 : Forces 14 118 12 [1,6,0,4,10,11,9,0,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step117488 : Forces 14 118 13 [1,6,0,4,10,0,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117489 : Forces 14 118 13 [1,6,12,4,10,0,9,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117490 : Forces 14 118 13 [1,6,0,4,10,12,9,11,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117491 : Forces 14 118 13 [1,6,0,4,10,0,9,11,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step152390 : Forces 14 118 14 [1,6,0,4,10,0,9,11,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step152391 : Forces 14 118 14 [1,6,13,4,10,0,9,11,8,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152392 : Forces 14 118 14 [1,6,0,4,10,13,9,11,8,0,12,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step152393 : Forces 14 118 14 [1,6,0,4,10,0,9,11,8,13,12,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step117492 : Forces 14 118 13 [1,6,0,4,10,0,9,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step152390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152391⟩, True.intro⟩, True.intro⟩, step152392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70813 : Forces 14 118 12 [1,6,0,4,10,0,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117489⟩, True.intro⟩, True.intro⟩, step117490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117491⟩, step117492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70814 : Forces 14 118 12 [1,6,0,4,10,0,9,0,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step70815 : Forces 14 118 12 [1,6,0,4,10,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37599 : Forces 14 118 11 [1,6,0,4,10,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70811⟩, True.intro⟩, True.intro⟩, step70812⟩, True.intro⟩, step70813⟩, True.intro⟩, step70814⟩, step70815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70816 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70817 : Forces 14 118 12 [1,6,11,4,0,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa495290712830f1ca40c51852882942),(666,p 0x36a94a49325071a2948),(667,p 0x36a94a4932107162948)] ?_
  decide +kernel

theorem step70818 : Forces 14 118 12 [1,6,0,4,11,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step70819 : Forces 14 118 12 [1,6,0,4,0,10,9,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step70820 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step117493 : Forces 14 118 13 [1,6,0,4,0,10,9,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117494 : Forces 14 118 13 [1,6,12,4,0,10,9,0,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117495 : Forces 14 118 13 [1,6,0,4,12,10,9,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152394 : Forces 14 118 14 [1,6,0,4,0,10,9,12,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152395 : Forces 14 118 14 [1,6,13,4,0,10,9,12,8,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step178525 : Forces 14 118 16 [1,6,0,4,13,10,9,12,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178526 : Forces 14 118 16 [1,6,15,4,13,10,9,12,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178527 : Forces 14 118 16 [1,6,0,4,13,10,9,12,8,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step169499 : Forces 14 118 15 [1,6,0,4,13,10,9,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step178525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152396 : Forces 14 118 14 [1,6,0,4,13,10,9,12,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169499
  decide +kernel

theorem step152397 : Forces 14 118 14 [1,6,0,4,0,10,9,12,8,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117496 : Forces 14 118 13 [1,6,0,4,0,10,9,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152395⟩, True.intro⟩, step152396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117497 : Forces 14 118 13 [1,6,0,4,0,10,9,0,8,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70821 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117494⟩, True.intro⟩, step117495⟩, True.intro⟩, True.intro⟩, step117496⟩, True.intro⟩, step117497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37600 : Forces 14 118 11 [1,6,0,4,0,10,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70817⟩, True.intro⟩, step70818⟩, True.intro⟩, True.intro⟩, step70819⟩, True.intro⟩, step70820⟩, step70821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70822 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70823 : Forces 14 118 12 [1,6,11,4,0,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step117498 : Forces 14 118 13 [1,6,0,4,11,0,9,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117499 : Forces 14 118 13 [1,6,12,4,11,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117500 : Forces 14 118 13 [1,6,0,4,11,12,9,10,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117501 : Forces 14 118 13 [1,6,0,4,11,0,9,10,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117502 : Forces 14 118 13 [1,6,0,4,11,0,9,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step70824 : Forces 14 118 12 [1,6,0,4,11,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117499⟩, True.intro⟩, True.intro⟩, step117500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117501⟩, step117502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117503 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117504 : Forces 14 118 13 [1,6,12,4,0,11,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117505 : Forces 14 118 13 [1,6,0,4,12,11,9,10,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117506 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step152398 : Forces 14 118 14 [1,6,0,4,0,11,9,10,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152399 : Forces 14 118 14 [1,6,13,4,0,11,9,10,8,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152400 : Forces 14 118 14 [1,6,0,4,13,11,9,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152401 : Forces 14 118 14 [1,6,0,4,0,11,9,10,8,13,12,3,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step117507 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step152398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152399⟩, True.intro⟩, step152400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70825 : Forces 14 118 12 [1,6,0,4,0,11,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117504⟩, True.intro⟩, step117505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117506⟩, step117507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70826 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step117508 : Forces 14 118 13 [1,6,0,4,0,0,9,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117509 : Forces 14 118 13 [1,6,12,4,0,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117510 : Forces 14 118 13 [1,6,0,4,12,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152402 : Forces 14 118 14 [1,6,0,4,0,12,9,10,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152403 : Forces 14 118 14 [1,6,13,4,0,12,9,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step178528 : Forces 14 118 16 [1,6,0,4,13,12,9,10,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step178529 : Forces 14 118 16 [1,6,15,4,13,12,9,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178530 : Forces 14 118 16 [1,6,0,4,13,12,9,10,8,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step169500 : Forces 14 118 15 [1,6,0,4,13,12,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step178528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152404 : Forces 14 118 14 [1,6,0,4,13,12,9,10,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169500
  decide +kernel

theorem step152405 : Forces 14 118 14 [1,6,0,4,0,12,9,10,8,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117511 : Forces 14 118 13 [1,6,0,4,0,12,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152403⟩, True.intro⟩, step152404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117512 : Forces 14 118 13 [1,6,0,4,0,0,9,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70827 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117509⟩, True.intro⟩, step117510⟩, step117511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37601 : Forces 14 118 11 [1,6,0,4,0,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70823⟩, True.intro⟩, step70824⟩, step70825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70826⟩, step70827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37602 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step70828 : Forces 14 118 12 [1,6,0,4,0,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step70829 : Forces 14 118 12 [1,6,11,4,0,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70830 : Forces 14 118 12 [1,6,0,4,11,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117513 : Forces 14 118 13 [1,6,0,4,0,11,9,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117514 : Forces 14 118 13 [1,6,12,4,0,11,9,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117515 : Forces 14 118 13 [1,6,0,4,12,11,9,0,8,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step117516 : Forces 14 118 13 [1,6,0,4,0,11,9,12,8,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117517 : Forces 14 118 13 [1,6,0,4,0,11,9,0,8,12,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step70831 : Forces 14 118 12 [1,6,0,4,0,11,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117514⟩, True.intro⟩, step117515⟩, True.intro⟩, True.intro⟩, step117516⟩, True.intro⟩, step117517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117518 : Forces 14 118 13 [1,6,0,4,0,0,9,11,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117519 : Forces 14 118 13 [1,6,12,4,0,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step169501 : Forces 14 118 15 [1,6,0,4,12,0,9,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169502 : Forces 14 118 15 [1,6,14,4,12,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185855 : Forces 14 118 18 [1,6,0,4,12,14,9,11,8,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185856 : Forces 14 118 18 [1,6,17,4,12,14,9,11,8,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step185857 : Forces 14 118 18 [1,6,0,4,12,14,9,11,8,17,10,3,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step183794 : Forces 14 118 17 [1,6,0,4,12,14,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step185855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178531 : Forces 14 118 16 [1,6,0,4,12,14,9,11,8,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183794
  decide +kernel

theorem step169503 : Forces 14 118 15 [1,6,0,4,12,14,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178531
  decide +kernel

theorem step169504 : Forces 14 118 15 [1,6,0,4,12,0,9,11,8,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152406 : Forces 14 118 14 [1,6,0,4,12,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169502⟩, True.intro⟩, True.intro⟩, step169503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117520 : Forces 14 118 13 [1,6,0,4,12,0,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152406
  decide +kernel

theorem step169505 : Forces 14 118 15 [1,6,0,4,0,12,9,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169506 : Forces 14 118 15 [1,6,14,4,0,12,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183795 : Forces 14 118 17 [1,6,0,4,14,12,9,11,8,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183796 : Forces 14 118 17 [1,6,16,4,14,12,9,11,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step183797 : Forces 14 118 17 [1,6,0,4,14,12,9,11,8,16,10,3,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step178532 : Forces 14 118 16 [1,6,0,4,14,12,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step183795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169507 : Forces 14 118 15 [1,6,0,4,14,12,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178532
  decide +kernel

theorem step169508 : Forces 14 118 15 [1,6,0,4,0,12,9,11,8,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step152407 : Forces 14 118 14 [1,6,0,4,0,12,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169506⟩, True.intro⟩, step169507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117521 : Forces 14 118 13 [1,6,0,4,0,12,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152407
  decide +kernel

theorem step117522 : Forces 14 118 13 [1,6,0,4,0,0,9,11,8,12,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step70832 : Forces 14 118 12 [1,6,0,4,0,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117519⟩, True.intro⟩, step117520⟩, step117521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70833 : Forces 14 118 12 [1,6,0,4,0,0,9,0,8,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step37603 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step70828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70829⟩, True.intro⟩, step70830⟩, step70831⟩, True.intro⟩, step70832⟩, True.intro⟩, step70833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20277 : Forces 14 118 10 [1,6,0,4,0,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37598⟩, True.intro⟩, step37599⟩, step37600⟩, True.intro⟩, step37601⟩, True.intro⟩, step37602⟩, step37603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37604 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37605 : Forces 14 118 11 [1,6,10,4,0,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step70834 : Forces 14 118 12 [1,6,0,4,10,0,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step70835 : Forces 14 118 12 [1,6,11,4,10,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step70836 : Forces 14 118 12 [1,6,0,4,10,11,0,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117523 : Forces 14 118 13 [1,6,0,4,10,0,11,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117524 : Forces 14 118 13 [1,6,12,4,10,0,11,9,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step117525 : Forces 14 118 13 [1,6,0,4,10,12,11,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117526 : Forces 14 118 13 [1,6,0,4,10,0,11,9,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117527 : Forces 14 118 13 [1,6,0,4,10,0,11,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70837 : Forces 14 118 12 [1,6,0,4,10,0,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117524⟩, True.intro⟩, True.intro⟩, step117525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117526⟩, step117527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70838 : Forces 14 118 12 [1,6,0,4,10,0,0,9,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step70839 : Forces 14 118 12 [1,6,0,4,10,0,0,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37606 : Forces 14 118 11 [1,6,0,4,10,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70835⟩, True.intro⟩, True.intro⟩, step70836⟩, step70837⟩, True.intro⟩, True.intro⟩, step70838⟩, step70839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70840 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70841 : Forces 14 118 12 [1,6,11,4,0,10,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step70842 : Forces 14 118 12 [1,6,0,4,11,10,0,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117528 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117529 : Forces 14 118 13 [1,6,12,4,0,10,11,9,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step117530 : Forces 14 118 13 [1,6,0,4,12,10,11,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117531 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117532 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70843 : Forces 14 118 12 [1,6,0,4,0,10,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117529⟩, True.intro⟩, step117530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117531⟩, step117532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117533 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117534 : Forces 14 118 13 [1,6,12,4,0,10,0,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117535 : Forces 14 118 13 [1,6,0,4,12,10,0,9,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152408 : Forces 14 118 14 [1,6,0,4,0,10,12,9,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152409 : Forces 14 118 14 [1,6,13,4,0,10,12,9,8,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152410 : Forces 14 118 14 [1,6,0,4,13,10,12,9,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152411 : Forces 14 118 14 [1,6,0,4,0,10,12,9,8,11,13,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117536 : Forces 14 118 13 [1,6,0,4,0,10,12,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step152408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152409⟩, True.intro⟩, step152410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117537 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70844 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step117533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117534⟩, True.intro⟩, step117535⟩, True.intro⟩, step117536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117538 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117539 : Forces 14 118 13 [1,6,12,4,0,10,0,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117540 : Forces 14 118 13 [1,6,0,4,12,10,0,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152412 : Forces 14 118 14 [1,6,0,4,0,10,12,9,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152413 : Forces 14 118 14 [1,6,13,4,0,10,12,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152414 : Forces 14 118 14 [1,6,0,4,13,10,12,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152415 : Forces 14 118 14 [1,6,0,4,0,10,12,9,8,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117541 : Forces 14 118 13 [1,6,0,4,0,10,12,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152413⟩, True.intro⟩, step152414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117542 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70845 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117539⟩, True.intro⟩, step117540⟩, True.intro⟩, step117541⟩, True.intro⟩, True.intro⟩, step117542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37607 : Forces 14 118 11 [1,6,0,4,0,10,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70841⟩, True.intro⟩, step70842⟩, True.intro⟩, step70843⟩, True.intro⟩, True.intro⟩, step70844⟩, step70845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70846 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step70847 : Forces 14 118 12 [1,6,11,4,0,0,10,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step117543 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117544 : Forces 14 118 13 [1,6,12,4,11,0,10,9,8,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step117545 : Forces 14 118 13 [1,6,0,4,11,12,10,9,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step117546 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117547 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70848 : Forces 14 118 12 [1,6,0,4,11,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117544⟩, True.intro⟩, True.intro⟩, step117545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117546⟩, step117547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117548 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117549 : Forces 14 118 13 [1,6,12,4,0,11,10,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117550 : Forces 14 118 13 [1,6,0,4,12,11,10,9,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152416 : Forces 14 118 14 [1,6,0,4,0,11,10,9,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152417 : Forces 14 118 14 [1,6,13,4,0,11,10,9,8,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152418 : Forces 14 118 14 [1,6,0,4,13,11,10,9,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152419 : Forces 14 118 14 [1,6,0,4,0,11,10,9,8,12,13,3,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step117551 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step152416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152417⟩, True.intro⟩, step152418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117552 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70849 : Forces 14 118 12 [1,6,0,4,0,11,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117549⟩, True.intro⟩, step117550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117551⟩, step117552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70850 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step117553 : Forces 14 118 13 [1,6,0,4,0,0,10,9,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117554 : Forces 14 118 13 [1,6,12,4,0,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117555 : Forces 14 118 13 [1,6,0,4,12,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152420 : Forces 14 118 14 [1,6,0,4,0,12,10,9,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152421 : Forces 14 118 14 [1,6,13,4,0,12,10,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152422 : Forces 14 118 14 [1,6,0,4,13,12,10,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152423 : Forces 14 118 14 [1,6,0,4,0,12,10,9,8,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117556 : Forces 14 118 13 [1,6,0,4,0,12,10,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152421⟩, True.intro⟩, step152422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117557 : Forces 14 118 13 [1,6,0,4,0,0,10,9,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step70851 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117554⟩, True.intro⟩, step117555⟩, step117556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37608 : Forces 14 118 11 [1,6,0,4,0,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70847⟩, True.intro⟩, step70848⟩, step70849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70850⟩, step70851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37609 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a99e39482c518828c2)] ?_
  decide +kernel

theorem step70852 : Forces 14 118 12 [1,6,0,4,0,0,0,9,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step70853 : Forces 14 118 12 [1,6,11,4,0,0,0,9,8,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70854 : Forces 14 118 12 [1,6,0,4,11,0,0,9,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117558 : Forces 14 118 13 [1,6,0,4,0,11,0,9,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117559 : Forces 14 118 13 [1,6,12,4,0,11,0,9,8,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229482641cc3462902946),(1,p 0x16a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step169509 : Forces 14 118 15 [1,6,0,4,12,11,0,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step169510 : Forces 14 118 15 [1,6,14,4,12,11,0,9,8,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step169511 : Forces 14 118 15 [1,6,0,4,12,11,14,9,8,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step169512 : Forces 14 118 15 [1,6,0,4,12,11,0,9,8,14,10,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step152424 : Forces 14 118 14 [1,6,0,4,12,11,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169511⟩, True.intro⟩, True.intro⟩, step169512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117560 : Forces 14 118 13 [1,6,0,4,12,11,0,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152424
  decide +kernel

theorem step169513 : Forces 14 118 15 [1,6,0,4,0,11,12,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169514 : Forces 14 118 15 [1,6,14,4,0,11,12,9,8,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step169515 : Forces 14 118 15 [1,6,0,4,14,11,12,9,8,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step169516 : Forces 14 118 15 [1,6,0,4,0,11,12,9,8,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152425 : Forces 14 118 14 [1,6,0,4,0,11,12,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169514⟩, True.intro⟩, step169515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117561 : Forces 14 118 13 [1,6,0,4,0,11,12,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152425
  decide +kernel

theorem step117562 : Forces 14 118 13 [1,6,0,4,0,11,0,9,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70855 : Forces 14 118 12 [1,6,0,4,0,11,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117559⟩, True.intro⟩, step117560⟩, True.intro⟩, step117561⟩, True.intro⟩, True.intro⟩, step117562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117563 : Forces 14 118 13 [1,6,0,4,0,0,11,9,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117564 : Forces 14 118 13 [1,6,12,4,0,0,11,9,8,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca5247962948),(1,p 0xa5286962948)] ?_
  decide +kernel

theorem step169517 : Forces 14 118 15 [1,6,0,4,12,0,11,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169518 : Forces 14 118 15 [1,6,14,4,12,0,11,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step186599 : Forces 14 118 19 [1,6,0,4,12,14,11,9,8,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186600 : Forces 14 118 19 [1,6,18,4,12,14,11,9,8,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step186601 : Forces 14 118 19 [1,6,0,4,12,14,11,9,8,18,10,3,2] [] Required := by
  refine collision 6 9 9 11 28 ?_
  decide +kernel

theorem step185858 : Forces 14 118 18 [1,6,0,4,12,14,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step186599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183798 : Forces 14 118 17 [1,6,0,4,12,14,11,9,8,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step185858
  decide +kernel

theorem step178533 : Forces 14 118 16 [1,6,0,4,12,14,11,9,8,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step183798
  decide +kernel

theorem step169519 : Forces 14 118 15 [1,6,0,4,12,14,11,9,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178533
  decide +kernel

theorem step169520 : Forces 14 118 15 [1,6,0,4,12,0,11,9,8,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step152426 : Forces 14 118 14 [1,6,0,4,12,0,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169518⟩, True.intro⟩, True.intro⟩, step169519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117565 : Forces 14 118 13 [1,6,0,4,12,0,11,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152426
  decide +kernel

theorem step169521 : Forces 14 118 15 [1,6,0,4,0,12,11,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169522 : Forces 14 118 15 [1,6,14,4,0,12,11,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183799 : Forces 14 118 17 [1,6,0,4,14,12,11,9,8,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183800 : Forces 14 118 17 [1,6,16,4,14,12,11,9,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step183801 : Forces 14 118 17 [1,6,0,4,14,12,11,9,8,16,10,3,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step178534 : Forces 14 118 16 [1,6,0,4,14,12,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step183799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169523 : Forces 14 118 15 [1,6,0,4,14,12,11,9,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178534
  decide +kernel

theorem step169524 : Forces 14 118 15 [1,6,0,4,0,12,11,9,8,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step152427 : Forces 14 118 14 [1,6,0,4,0,12,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169522⟩, True.intro⟩, step169523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117566 : Forces 14 118 13 [1,6,0,4,0,12,11,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152427
  decide +kernel

theorem step117567 : Forces 14 118 13 [1,6,0,4,0,0,11,9,8,12,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step70856 : Forces 14 118 12 [1,6,0,4,0,0,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117564⟩, True.intro⟩, step117565⟩, step117566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70857 : Forces 14 118 12 [1,6,0,4,0,0,0,9,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37610 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step70852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70853⟩, True.intro⟩, step70854⟩, step70855⟩, step70856⟩, True.intro⟩, True.intro⟩, step70857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20278 : Forces 14 118 10 [1,6,0,4,0,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37605⟩, True.intro⟩, step37606⟩, step37607⟩, step37608⟩, True.intro⟩, True.intro⟩, step37609⟩, step37610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20279 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

end Pure14L118
