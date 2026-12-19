import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30623 : Forces 14 118 11 [1,3,0,0,0,7,0,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56730 : Forces 14 118 12 [1,3,10,0,0,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56731 : Forces 14 118 12 [1,3,10,11,0,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step97377 : Forces 14 118 13 [1,3,10,0,11,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97378 : Forces 14 118 13 [1,3,10,12,11,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175181 : Forces 14 118 16 [1,3,10,0,11,7,12,9,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175182 : Forces 14 118 16 [1,3,10,15,11,7,12,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step181710 : Forces 14 118 17 [1,3,10,0,11,7,12,9,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181711 : Forces 14 118 17 [1,3,10,16,11,7,12,9,15,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step181712 : Forces 14 118 17 [1,3,10,0,11,7,12,9,15,5,16,6,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step175183 : Forces 14 118 16 [1,3,10,0,11,7,12,9,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175184 : Forces 14 118 16 [1,3,10,0,11,7,12,9,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step164435 : Forces 14 118 15 [1,3,10,0,11,7,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175183⟩, True.intro⟩, step175184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138659 : Forces 14 118 14 [1,3,10,0,11,7,12,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164435
  decide +kernel

theorem step97379 : Forces 14 118 13 [1,3,10,0,11,7,12,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138659
  decide +kernel

theorem step175185 : Forces 14 118 16 [1,3,10,0,11,7,0,9,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175186 : Forces 14 118 16 [1,3,10,15,11,7,0,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step181713 : Forces 14 118 17 [1,3,10,0,11,7,15,9,12,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181714 : Forces 14 118 17 [1,3,10,16,11,7,15,9,12,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step181715 : Forces 14 118 17 [1,3,10,0,11,7,15,9,12,5,16,6,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step175187 : Forces 14 118 16 [1,3,10,0,11,7,15,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step181713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175188 : Forces 14 118 16 [1,3,10,0,11,7,0,9,12,5,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step164436 : Forces 14 118 15 [1,3,10,0,11,7,0,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175186⟩, True.intro⟩, True.intro⟩, step175187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138660 : Forces 14 118 14 [1,3,10,0,11,7,0,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164436
  decide +kernel

theorem step97380 : Forces 14 118 13 [1,3,10,0,11,7,0,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138660
  decide +kernel

theorem step97381 : Forces 14 118 13 [1,3,10,0,11,7,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56732 : Forces 14 118 12 [1,3,10,0,11,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97378⟩, True.intro⟩, True.intro⟩, step97379⟩, True.intro⟩, step97380⟩, True.intro⟩, step97381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97382 : Forces 14 118 13 [1,3,10,0,0,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97383 : Forces 14 118 13 [1,3,10,12,0,7,11,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step175189 : Forces 14 118 16 [1,3,10,0,12,7,11,9,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175190 : Forces 14 118 16 [1,3,10,15,12,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step175191 : Forces 14 118 16 [1,3,10,0,12,7,11,9,15,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175192 : Forces 14 118 16 [1,3,10,0,12,7,11,9,0,5,15,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step164437 : Forces 14 118 15 [1,3,10,0,12,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175191⟩, True.intro⟩, step175192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138661 : Forces 14 118 14 [1,3,10,0,12,7,11,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164437
  decide +kernel

theorem step97384 : Forces 14 118 13 [1,3,10,0,12,7,11,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138661
  decide +kernel

theorem step175193 : Forces 14 118 16 [1,3,10,0,0,7,11,9,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step181716 : Forces 14 118 17 [1,3,10,15,0,7,11,9,12,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step181717 : Forces 14 118 17 [1,3,10,15,16,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 1 5 5 10 44 ?_
  decide +kernel

theorem step181718 : Forces 14 118 17 [1,3,10,15,0,7,11,9,12,5,16,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step175194 : Forces 14 118 16 [1,3,10,15,0,7,11,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step181716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181719 : Forces 14 118 17 [1,3,10,0,15,7,11,9,12,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181720 : Forces 14 118 17 [1,3,10,16,15,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step181721 : Forces 14 118 17 [1,3,10,0,15,7,11,9,12,5,16,6,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step175195 : Forces 14 118 16 [1,3,10,0,15,7,11,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step181719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175196 : Forces 14 118 16 [1,3,10,0,0,7,11,9,12,5,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step164438 : Forces 14 118 15 [1,3,10,0,0,7,11,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175194⟩, step175195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138662 : Forces 14 118 14 [1,3,10,0,0,7,11,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164438
  decide +kernel

theorem step97385 : Forces 14 118 13 [1,3,10,0,0,7,11,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138662
  decide +kernel

theorem step97386 : Forces 14 118 13 [1,3,10,0,0,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56733 : Forces 14 118 12 [1,3,10,0,0,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97383⟩, step97384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97385⟩, True.intro⟩, step97386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97387 : Forces 14 118 13 [1,3,10,0,0,7,0,9,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step97388 : Forces 14 118 13 [1,3,10,12,0,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step175197 : Forces 14 118 16 [1,3,10,0,12,7,0,9,11,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175198 : Forces 14 118 16 [1,3,10,15,12,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step185285 : Forces 14 118 18 [1,3,10,0,12,7,15,9,11,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185286 : Forces 14 118 18 [1,3,10,17,12,7,15,9,11,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 42 ?_
  decide +kernel

theorem step185287 : Forces 14 118 18 [1,3,10,0,12,7,15,9,11,5,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step181722 : Forces 14 118 17 [1,3,10,0,12,7,15,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step185285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175199 : Forces 14 118 16 [1,3,10,0,12,7,15,9,11,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step181722
  decide +kernel

theorem step175200 : Forces 14 118 16 [1,3,10,0,12,7,0,9,11,5,15,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step164439 : Forces 14 118 15 [1,3,10,0,12,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step175197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175198⟩, True.intro⟩, True.intro⟩, step175199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138663 : Forces 14 118 14 [1,3,10,0,12,7,0,9,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164439
  decide +kernel

theorem step97389 : Forces 14 118 13 [1,3,10,0,12,7,0,9,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138663
  decide +kernel

theorem step175201 : Forces 14 118 16 [1,3,10,0,0,7,12,9,11,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step175202 : Forces 14 118 16 [1,3,10,15,0,7,12,9,11,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step185288 : Forces 14 118 18 [1,3,10,0,15,7,12,9,11,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185289 : Forces 14 118 18 [1,3,10,17,15,7,12,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 32 ?_
  decide +kernel

theorem step185290 : Forces 14 118 18 [1,3,10,0,15,7,12,9,11,5,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step181723 : Forces 14 118 17 [1,3,10,0,15,7,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step185288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175203 : Forces 14 118 16 [1,3,10,0,15,7,12,9,11,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step181723
  decide +kernel

theorem step175204 : Forces 14 118 16 [1,3,10,0,0,7,12,9,11,5,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step164440 : Forces 14 118 15 [1,3,10,0,0,7,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step175201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175202⟩, step175203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138664 : Forces 14 118 14 [1,3,10,0,0,7,12,9,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164440
  decide +kernel

theorem step97390 : Forces 14 118 13 [1,3,10,0,0,7,12,9,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138664
  decide +kernel

theorem step97391 : Forces 14 118 13 [1,3,10,0,0,7,0,9,11,5,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step56734 : Forces 14 118 12 [1,3,10,0,0,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97388⟩, step97389⟩, True.intro⟩, step97390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56735 : Forces 14 118 12 [1,3,10,0,0,7,0,9,0,5,11,6,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30624 : Forces 14 118 11 [1,3,10,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56731⟩, step56732⟩, True.intro⟩, step56733⟩, True.intro⟩, step56734⟩, True.intro⟩, step56735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56736 : Forces 14 118 12 [1,3,0,10,0,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step56737 : Forces 14 118 12 [1,3,11,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0a9473111ca40c51862883142),(454,p 0x6cd5a8a94941320e61e3148),(455,p 0x6cd5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step97392 : Forces 14 118 13 [1,3,0,10,11,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97393 : Forces 14 118 13 [1,3,12,10,11,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step97394 : Forces 14 118 13 [1,3,0,10,11,7,12,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97395 : Forces 14 118 13 [1,3,0,10,11,7,0,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step97396 : Forces 14 118 13 [1,3,0,10,11,7,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56738 : Forces 14 118 12 [1,3,0,10,11,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97394⟩, True.intro⟩, step97395⟩, True.intro⟩, step97396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97397 : Forces 14 118 13 [1,3,0,10,0,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step138665 : Forces 14 118 14 [1,3,12,10,0,7,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step138666 : Forces 14 118 14 [1,3,12,10,13,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step138667 : Forces 14 118 14 [1,3,12,10,0,7,11,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138668 : Forces 14 118 14 [1,3,12,10,0,7,11,9,0,5,13,6,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step97398 : Forces 14 118 13 [1,3,12,10,0,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138667⟩, True.intro⟩, step138668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138669 : Forces 14 118 14 [1,3,0,10,12,7,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138670 : Forces 14 118 14 [1,3,13,10,12,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step138671 : Forces 14 118 14 [1,3,0,10,12,7,11,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138672 : Forces 14 118 14 [1,3,0,10,12,7,11,9,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97399 : Forces 14 118 13 [1,3,0,10,12,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138671⟩, True.intro⟩, step138672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138673 : Forces 14 118 14 [1,3,0,10,0,7,11,9,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138674 : Forces 14 118 14 [1,3,13,10,0,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138675 : Forces 14 118 14 [1,3,0,10,13,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step138676 : Forces 14 118 14 [1,3,0,10,0,7,11,9,12,5,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step97400 : Forces 14 118 13 [1,3,0,10,0,7,11,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138674⟩, True.intro⟩, step138675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97401 : Forces 14 118 13 [1,3,0,10,0,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56739 : Forces 14 118 12 [1,3,0,10,0,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97398⟩, True.intro⟩, step97399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97400⟩, True.intro⟩, step97401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97402 : Forces 14 118 13 [1,3,0,10,0,7,0,9,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step97403 : Forces 14 118 13 [1,3,12,10,0,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97404 : Forces 14 118 13 [1,3,0,10,12,7,0,9,11,5,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step97405 : Forces 14 118 13 [1,3,0,10,0,7,12,9,11,5,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step97406 : Forces 14 118 13 [1,3,0,10,0,7,0,9,11,5,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step56740 : Forces 14 118 12 [1,3,0,10,0,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97403⟩, True.intro⟩, step97404⟩, True.intro⟩, step97405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56741 : Forces 14 118 12 [1,3,0,10,0,7,0,9,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30625 : Forces 14 118 11 [1,3,0,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56737⟩, True.intro⟩, step56738⟩, True.intro⟩, step56739⟩, True.intro⟩, step56740⟩, True.intro⟩, step56741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56742 : Forces 14 118 12 [1,3,0,0,10,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97407 : Forces 14 118 13 [1,3,11,0,10,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97408 : Forces 14 118 13 [1,3,11,12,10,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step138677 : Forces 14 118 14 [1,3,11,0,10,7,12,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138678 : Forces 14 118 14 [1,3,11,13,10,7,12,9,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step181724 : Forces 14 118 17 [1,3,11,0,10,7,12,9,13,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181725 : Forces 14 118 17 [1,3,11,16,10,7,12,9,13,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step181726 : Forces 14 118 17 [1,3,11,0,10,7,12,9,13,5,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step175205 : Forces 14 118 16 [1,3,11,0,10,7,12,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step181724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164441 : Forces 14 118 15 [1,3,11,0,10,7,12,9,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175205
  decide +kernel

theorem step138679 : Forces 14 118 14 [1,3,11,0,10,7,12,9,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164441
  decide +kernel

theorem step138680 : Forces 14 118 14 [1,3,11,0,10,7,12,9,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97409 : Forces 14 118 13 [1,3,11,0,10,7,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138679⟩, True.intro⟩, step138680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97410 : Forces 14 118 13 [1,3,11,0,10,7,0,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97411 : Forces 14 118 13 [1,3,11,0,10,7,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56743 : Forces 14 118 12 [1,3,11,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97408⟩, True.intro⟩, True.intro⟩, step97409⟩, True.intro⟩, step97410⟩, True.intro⟩, step97411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97412 : Forces 14 118 13 [1,3,0,11,10,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97413 : Forces 14 118 13 [1,3,12,11,10,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step97414 : Forces 14 118 13 [1,3,0,11,10,7,12,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97415 : Forces 14 118 13 [1,3,0,11,10,7,0,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97416 : Forces 14 118 13 [1,3,0,11,10,7,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56744 : Forces 14 118 12 [1,3,0,11,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97414⟩, True.intro⟩, step97415⟩, True.intro⟩, step97416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97417 : Forces 14 118 13 [1,3,0,0,10,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138681 : Forces 14 118 14 [1,3,12,0,10,7,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138682 : Forces 14 118 14 [1,3,12,13,10,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138683 : Forces 14 118 14 [1,3,12,0,10,7,11,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138684 : Forces 14 118 14 [1,3,12,0,10,7,11,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step97418 : Forces 14 118 13 [1,3,12,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138683⟩, True.intro⟩, step138684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138685 : Forces 14 118 14 [1,3,0,12,10,7,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138686 : Forces 14 118 14 [1,3,13,12,10,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138687 : Forces 14 118 14 [1,3,0,12,10,7,11,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138688 : Forces 14 118 14 [1,3,0,12,10,7,11,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step97419 : Forces 14 118 13 [1,3,0,12,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138687⟩, True.intro⟩, step138688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97420 : Forces 14 118 13 [1,3,0,0,10,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97421 : Forces 14 118 13 [1,3,0,0,10,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56745 : Forces 14 118 12 [1,3,0,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97418⟩, step97419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97420⟩, True.intro⟩, step97421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56746 : Forces 14 118 12 [1,3,0,0,10,7,0,9,11,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56747 : Forces 14 118 12 [1,3,0,0,10,7,0,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30626 : Forces 14 118 11 [1,3,0,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56743⟩, step56744⟩, True.intro⟩, True.intro⟩, step56745⟩, True.intro⟩, step56746⟩, True.intro⟩, step56747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56748 : Forces 14 118 12 [1,3,0,0,0,7,10,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97422 : Forces 14 118 13 [1,3,11,0,0,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97423 : Forces 14 118 13 [1,3,11,12,0,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step97424 : Forces 14 118 13 [1,3,11,0,12,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97425 : Forces 14 118 13 [1,3,11,0,0,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97426 : Forces 14 118 13 [1,3,11,0,0,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56749 : Forces 14 118 12 [1,3,11,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97423⟩, step97424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97425⟩, True.intro⟩, step97426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97427 : Forces 14 118 13 [1,3,0,11,0,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97428 : Forces 14 118 13 [1,3,12,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step97429 : Forces 14 118 13 [1,3,0,11,12,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97430 : Forces 14 118 13 [1,3,0,11,0,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97431 : Forces 14 118 13 [1,3,0,11,0,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56750 : Forces 14 118 12 [1,3,0,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97428⟩, True.intro⟩, step97429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97430⟩, True.intro⟩, step97431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97432 : Forces 14 118 13 [1,3,0,0,11,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138689 : Forces 14 118 14 [1,3,12,0,11,7,10,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138690 : Forces 14 118 14 [1,3,12,13,11,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138691 : Forces 14 118 14 [1,3,12,0,11,7,10,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138692 : Forces 14 118 14 [1,3,12,0,11,7,10,9,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97433 : Forces 14 118 13 [1,3,12,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138691⟩, True.intro⟩, step138692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138693 : Forces 14 118 14 [1,3,0,12,11,7,10,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138694 : Forces 14 118 14 [1,3,13,12,11,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step138695 : Forces 14 118 14 [1,3,0,12,11,7,10,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138696 : Forces 14 118 14 [1,3,0,12,11,7,10,9,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97434 : Forces 14 118 13 [1,3,0,12,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138695⟩, True.intro⟩, step138696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97435 : Forces 14 118 13 [1,3,0,0,11,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97436 : Forces 14 118 13 [1,3,0,0,11,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56751 : Forces 14 118 12 [1,3,0,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97433⟩, step97434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97435⟩, True.intro⟩, step97436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97437 : Forces 14 118 13 [1,3,0,0,0,7,10,9,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step97438 : Forces 14 118 13 [1,3,12,0,0,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97439 : Forces 14 118 13 [1,3,0,12,0,7,10,9,11,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97440 : Forces 14 118 13 [1,3,0,0,12,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97441 : Forces 14 118 13 [1,3,0,0,0,7,10,9,11,5,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step56752 : Forces 14 118 12 [1,3,0,0,0,7,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97438⟩, step97439⟩, step97440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56753 : Forces 14 118 12 [1,3,0,0,0,7,10,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30627 : Forces 14 118 11 [1,3,0,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56749⟩, step56750⟩, step56751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56752⟩, True.intro⟩, step56753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56754 : Forces 14 118 12 [1,3,0,0,0,7,0,9,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step56755 : Forces 14 118 12 [1,3,11,0,0,7,0,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56756 : Forces 14 118 12 [1,3,0,11,0,7,0,9,10,5,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x366ad435691ab41528e622394834618830c2),(323,p 0x1b356a16b49524e61e314824418820c2),(322,p 0x739c18c6)] ?_
  decide +kernel

theorem step56757 : Forces 14 118 12 [1,3,0,0,11,7,0,9,10,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56758 : Forces 14 118 12 [1,3,0,0,0,7,11,9,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56759 : Forces 14 118 12 [1,3,0,0,0,7,0,9,10,5,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step30628 : Forces 14 118 11 [1,3,0,0,0,7,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56755⟩, step56756⟩, step56757⟩, True.intro⟩, step56758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30629 : Forces 14 118 11 [1,3,0,0,0,7,0,9,0,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step16590 : Forces 14 118 10 [1,3,0,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30624⟩, step30625⟩, step30626⟩, True.intro⟩, step30627⟩, True.intro⟩, step30628⟩, True.intro⟩, step30629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30630 : Forces 14 118 11 [1,3,0,0,0,7,0,0,9,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30631 : Forces 14 118 11 [1,3,10,0,0,7,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30632 : Forces 14 118 11 [1,3,0,10,0,7,0,0,9,5,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad25d528e622394834618830c2),(1,p 0x6cd5a86ad25d528e622394834518828c2),(2,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step56760 : Forces 14 118 12 [1,3,0,0,10,7,0,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56761 : Forces 14 118 12 [1,3,11,0,10,7,0,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56762 : Forces 14 118 12 [1,3,0,11,10,7,0,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step97442 : Forces 14 118 13 [1,3,0,0,10,7,11,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97443 : Forces 14 118 13 [1,3,12,0,10,7,11,0,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step97444 : Forces 14 118 13 [1,3,0,12,10,7,11,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97445 : Forces 14 118 13 [1,3,0,0,10,7,11,12,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step97446 : Forces 14 118 13 [1,3,0,0,10,7,11,0,9,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56763 : Forces 14 118 12 [1,3,0,0,10,7,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97443⟩, step97444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97445⟩, True.intro⟩, True.intro⟩, step97446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56764 : Forces 14 118 12 [1,3,0,0,10,7,0,11,9,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56765 : Forces 14 118 12 [1,3,0,0,10,7,0,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30633 : Forces 14 118 11 [1,3,0,0,10,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56761⟩, step56762⟩, True.intro⟩, True.intro⟩, step56763⟩, step56764⟩, True.intro⟩, True.intro⟩, step56765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56766 : Forces 14 118 12 [1,3,0,0,0,7,10,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56767 : Forces 14 118 12 [1,3,11,0,0,7,10,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step97447 : Forces 14 118 13 [1,3,0,11,0,7,10,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step138697 : Forces 14 118 14 [1,3,12,11,0,7,10,0,9,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138698 : Forces 14 118 14 [1,3,12,11,13,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step138699 : Forces 14 118 14 [1,3,12,11,0,7,10,13,9,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step138700 : Forces 14 118 14 [1,3,12,11,0,7,10,0,9,5,13,6,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step97448 : Forces 14 118 13 [1,3,12,11,0,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step138697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138698⟩, True.intro⟩, True.intro⟩, step138699⟩, True.intro⟩, True.intro⟩, step138700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97449 : Forces 14 118 13 [1,3,0,11,12,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97450 : Forces 14 118 13 [1,3,0,11,0,7,10,12,9,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97451 : Forces 14 118 13 [1,3,0,11,0,7,10,0,9,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56768 : Forces 14 118 12 [1,3,0,11,0,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97448⟩, True.intro⟩, step97449⟩, True.intro⟩, True.intro⟩, step97450⟩, True.intro⟩, True.intro⟩, step97451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97452 : Forces 14 118 13 [1,3,0,0,11,7,10,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97453 : Forces 14 118 13 [1,3,12,0,11,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step97454 : Forces 14 118 13 [1,3,0,12,11,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97455 : Forces 14 118 13 [1,3,0,0,11,7,10,12,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step97456 : Forces 14 118 13 [1,3,0,0,11,7,10,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56769 : Forces 14 118 12 [1,3,0,0,11,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97453⟩, step97454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97455⟩, True.intro⟩, True.intro⟩, step97456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56770 : Forces 14 118 12 [1,3,0,0,0,7,10,11,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56771 : Forces 14 118 12 [1,3,0,0,0,7,10,0,9,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30634 : Forces 14 118 11 [1,3,0,0,0,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56767⟩, step56768⟩, step56769⟩, True.intro⟩, True.intro⟩, step56770⟩, True.intro⟩, True.intro⟩, step56771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30635 : Forces 14 118 11 [1,3,0,0,0,7,0,10,9,5,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a86ad231682a51cc44f34618830c2),(645,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step30636 : Forces 14 118 11 [1,3,0,0,0,7,0,0,9,5,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step16591 : Forces 14 118 10 [1,3,0,0,0,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step30630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30631⟩, step30632⟩, step30633⟩, True.intro⟩, step30634⟩, step30635⟩, True.intro⟩, True.intro⟩, step30636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16592 : Forces 14 118 10 [1,3,0,0,0,7,0,0,0,5,9,6,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16593 : Forces 14 118 10 [1,3,0,0,0,0,7,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
