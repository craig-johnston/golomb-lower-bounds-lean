import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31210 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step31211 : Forces 14 118 11 [1,3,10,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57491 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step57492 : Forces 14 118 12 [1,3,11,10,8,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139493 : Forces 14 118 14 [1,3,0,10,8,11,0,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139494 : Forces 14 118 14 [1,3,13,10,8,11,0,6,0,0,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step139495 : Forces 14 118 14 [1,3,0,10,8,11,13,6,0,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step139496 : Forces 14 118 14 [1,3,0,10,8,11,0,6,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139497 : Forces 14 118 14 [1,3,0,10,8,11,0,6,0,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98490 : Forces 14 118 13 [1,3,0,10,8,11,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139495⟩, True.intro⟩, step139496⟩, step139497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57493 : Forces 14 118 12 [1,3,0,10,8,11,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98490
  decide +kernel

theorem step139498 : Forces 14 118 14 [1,3,0,10,8,0,11,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139499 : Forces 14 118 14 [1,3,13,10,8,0,11,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175558 : Forces 14 118 16 [1,3,0,10,8,13,11,6,0,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step175559 : Forces 14 118 16 [1,3,15,10,8,13,11,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step175560 : Forces 14 118 16 [1,3,0,10,8,13,11,6,15,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step181903 : Forces 14 118 17 [1,3,0,10,8,13,11,6,0,15,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181904 : Forces 14 118 17 [1,3,16,10,8,13,11,6,0,15,5,7,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step181905 : Forces 14 118 17 [1,3,0,10,8,13,11,6,16,15,5,7,2] [] Required := by
  refine collision 3 6 8 10 31 ?_
  decide +kernel

theorem step175561 : Forces 14 118 16 [1,3,0,10,8,13,11,6,0,15,5,7,2] [] Required := by
  refine splitGap ?_ step181903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164896 : Forces 14 118 15 [1,3,0,10,8,13,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step175558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175560⟩, step175561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139500 : Forces 14 118 14 [1,3,0,10,8,13,11,6,0,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164896
  decide +kernel

theorem step175562 : Forces 14 118 16 [1,3,0,10,8,0,11,6,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175563 : Forces 14 118 16 [1,3,15,10,8,0,11,6,13,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181906 : Forces 14 118 17 [1,3,0,10,8,15,11,6,13,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181907 : Forces 14 118 17 [1,3,16,10,8,15,11,6,13,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181908 : Forces 14 118 17 [1,3,0,10,8,15,11,6,13,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175564 : Forces 14 118 16 [1,3,0,10,8,15,11,6,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step181906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175565 : Forces 14 118 16 [1,3,0,10,8,0,11,6,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164897 : Forces 14 118 15 [1,3,0,10,8,0,11,6,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175563⟩, True.intro⟩, True.intro⟩, step175564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139501 : Forces 14 118 14 [1,3,0,10,8,0,11,6,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164897
  decide +kernel

theorem step139502 : Forces 14 118 14 [1,3,0,10,8,0,11,6,0,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98491 : Forces 14 118 13 [1,3,0,10,8,0,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139499⟩, True.intro⟩, True.intro⟩, step139500⟩, True.intro⟩, True.intro⟩, step139501⟩, step139502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57494 : Forces 14 118 12 [1,3,0,10,8,0,11,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98491
  decide +kernel

theorem step139503 : Forces 14 118 14 [1,3,0,10,8,0,0,6,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step139504 : Forces 14 118 14 [1,3,13,10,8,0,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175566 : Forces 14 118 16 [1,3,0,10,8,13,0,6,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175567 : Forces 14 118 16 [1,3,15,10,8,13,0,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step175568 : Forces 14 118 16 [1,3,0,10,8,13,15,6,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175569 : Forces 14 118 16 [1,3,0,10,8,13,0,6,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step164898 : Forces 14 118 15 [1,3,0,10,8,13,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175568⟩, True.intro⟩, True.intro⟩, step175569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139505 : Forces 14 118 14 [1,3,0,10,8,13,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164898
  decide +kernel

theorem step139506 : Forces 14 118 14 [1,3,0,10,8,0,13,6,11,0,5,7,2] [] Required := by
  refine priced 9999 [(476,p 0xd9aa48d520528e4c831439882c518828c2),(1905,p 0x2d4a1a318a1c318818c2),(1905,p 0x318c)] ?_
  decide +kernel

theorem step139507 : Forces 14 118 14 [1,3,0,10,8,0,0,6,11,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98492 : Forces 14 118 13 [1,3,0,10,8,0,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139504⟩, True.intro⟩, True.intro⟩, step139505⟩, step139506⟩, True.intro⟩, True.intro⟩, step139507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57495 : Forces 14 118 12 [1,3,0,10,8,0,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98492
  decide +kernel

theorem step57496 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,11,5,7,2] [] Required := by
  refine priced 9999 [(196,p 0xd9a94174c831441882c518828c2),(294,p 0xd9a941544731431882c518828c2),(1863,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31212 : Forces 14 118 11 [1,3,0,10,8,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57492⟩, True.intro⟩, True.intro⟩, step57493⟩, step57494⟩, True.intro⟩, step57495⟩, step57496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57497 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step57498 : Forces 14 118 12 [1,3,11,0,8,10,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139508 : Forces 14 118 14 [1,3,0,11,8,10,0,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139509 : Forces 14 118 14 [1,3,13,11,8,10,0,6,0,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x65325282239cc),(1,p 0x154c94a041ce),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step139510 : Forces 14 118 14 [1,3,0,11,8,10,13,6,0,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139511 : Forces 14 118 14 [1,3,0,11,8,10,0,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139512 : Forces 14 118 14 [1,3,0,11,8,10,0,6,0,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98493 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139510⟩, True.intro⟩, step139511⟩, step139512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57499 : Forces 14 118 12 [1,3,0,11,8,10,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98493
  decide +kernel

theorem step57500 : Forces 14 118 12 [1,3,0,0,8,10,11,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step139513 : Forces 14 118 14 [1,3,0,0,8,10,0,6,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139514 : Forces 14 118 14 [1,3,13,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175570 : Forces 14 118 16 [1,3,0,13,8,10,0,6,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175571 : Forces 14 118 16 [1,3,15,13,8,10,0,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step175572 : Forces 14 118 16 [1,3,0,13,8,10,15,6,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step175573 : Forces 14 118 16 [1,3,0,13,8,10,0,6,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step164899 : Forces 14 118 15 [1,3,0,13,8,10,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175572⟩, True.intro⟩, True.intro⟩, step175573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139515 : Forces 14 118 14 [1,3,0,13,8,10,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164899
  decide +kernel

theorem step139516 : Forces 14 118 14 [1,3,0,0,8,10,13,6,11,0,5,7,2] [] Required := by
  refine priced 9997 [(526,p 0x366a92354814a38f34518828c2),(1579,p 0x16a50b1c318818c2),(1053,p 0x2108)] ?_
  decide +kernel

theorem step139517 : Forces 14 118 14 [1,3,0,0,8,10,0,6,11,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98494 : Forces 14 118 13 [1,3,0,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139514⟩, step139515⟩, True.intro⟩, True.intro⟩, step139516⟩, True.intro⟩, True.intro⟩, step139517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57501 : Forces 14 118 12 [1,3,0,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98494
  decide +kernel

theorem step57502 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,11,5,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x5ca4a088e730b1c318818c2),(2222,p 0x4c94a088e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step31213 : Forces 14 118 11 [1,3,0,0,8,10,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57498⟩, step57499⟩, True.intro⟩, True.intro⟩, step57500⟩, True.intro⟩, step57501⟩, step57502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57503 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57504 : Forces 14 118 12 [1,3,11,0,8,0,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139518 : Forces 14 118 14 [1,3,0,11,8,0,10,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139519 : Forces 14 118 14 [1,3,13,11,8,0,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step139520 : Forces 14 118 14 [1,3,0,11,8,13,10,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step139521 : Forces 14 118 14 [1,3,0,11,8,0,10,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139522 : Forces 14 118 14 [1,3,0,11,8,0,10,6,0,13,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step98495 : Forces 14 118 13 [1,3,0,11,8,0,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139519⟩, True.intro⟩, True.intro⟩, step139520⟩, True.intro⟩, True.intro⟩, step139521⟩, step139522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57505 : Forces 14 118 12 [1,3,0,11,8,0,10,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98495
  decide +kernel

theorem step57506 : Forces 14 118 12 [1,3,0,0,8,11,10,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step57507 : Forces 14 118 12 [1,3,0,0,8,0,10,6,11,0,5,7,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40a51c992628f2c518828c2),(1905,p 0xb52868c628b1c318818c2),(1429,p 0x63182108)] ?_
  decide +kernel

theorem step57508 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,11,5,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step31214 : Forces 14 118 11 [1,3,0,0,8,0,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57504⟩, step57505⟩, True.intro⟩, step57506⟩, True.intro⟩, True.intro⟩, step57507⟩, step57508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31215 : Forces 14 118 11 [1,3,0,0,8,0,0,6,10,0,5,7,2] [] Required := by
  refine priced 9997 [(526,p 0x366a9235482a992628f34518828c2),(1579,p 0x2d4a2268c628b1c318818c2),(1053,p 0x3c63182108)] ?_
  decide +kernel

theorem step31216 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,10,5,7,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282e99062912c518828c2),(667,p 0x1525282288c628b1c318818c2),(1667,p 0x1325282268c628b1c318818c2),(666,p 0x63182108)] ?_
  decide +kernel

theorem step17084 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31211⟩, step31212⟩, True.intro⟩, step31213⟩, step31214⟩, True.intro⟩, step31215⟩, step31216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8303 : Forces 14 118 9 [1,3,0,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17084
  decide +kernel

theorem step31217 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step31218 : Forces 14 118 11 [1,3,10,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57509 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57510 : Forces 14 118 12 [1,3,11,10,0,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139523 : Forces 14 118 14 [1,3,0,10,11,8,0,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139524 : Forces 14 118 14 [1,3,13,10,11,8,0,6,0,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x65325282239cc),(1,p 0x154c94a041ce),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step139525 : Forces 14 118 14 [1,3,0,10,11,8,13,6,0,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step139526 : Forces 14 118 14 [1,3,0,10,11,8,0,6,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step175574 : Forces 14 118 16 [1,3,0,10,11,8,0,6,0,13,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step175575 : Forces 14 118 16 [1,3,15,10,11,8,0,6,0,13,5,7,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step175576 : Forces 14 118 16 [1,3,0,10,11,8,15,6,0,13,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step175577 : Forces 14 118 16 [1,3,0,10,11,8,0,6,15,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step164900 : Forces 14 118 15 [1,3,0,10,11,8,0,6,0,13,5,7,2] [] Required := by
  refine splitGap ?_ step175574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175576⟩, True.intro⟩, step175577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139527 : Forces 14 118 14 [1,3,0,10,11,8,0,6,0,13,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164900
  decide +kernel

theorem step98496 : Forces 14 118 13 [1,3,0,10,11,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139525⟩, True.intro⟩, step139526⟩, step139527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57511 : Forces 14 118 12 [1,3,0,10,11,8,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98496
  decide +kernel

theorem step139528 : Forces 14 118 14 [1,3,0,10,0,8,11,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step139529 : Forces 14 118 14 [1,3,13,10,0,8,11,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139530 : Forces 14 118 14 [1,3,0,10,13,8,11,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step139531 : Forces 14 118 14 [1,3,0,10,0,8,11,6,13,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139532 : Forces 14 118 14 [1,3,0,10,0,8,11,6,0,13,5,7,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step98497 : Forces 14 118 13 [1,3,0,10,0,8,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139529⟩, True.intro⟩, step139530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139531⟩, step139532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57512 : Forces 14 118 12 [1,3,0,10,0,8,11,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98497
  decide +kernel

theorem step139533 : Forces 14 118 14 [1,3,0,10,0,8,0,6,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139534 : Forces 14 118 14 [1,3,13,10,0,8,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175578 : Forces 14 118 16 [1,3,0,10,13,8,0,6,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step181909 : Forces 14 118 17 [1,3,15,10,13,8,0,6,11,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step181910 : Forces 14 118 17 [1,3,15,10,13,8,16,6,11,0,5,7,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step181911 : Forces 14 118 17 [1,3,15,10,13,8,0,6,11,16,5,7,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step175579 : Forces 14 118 16 [1,3,15,10,13,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step181909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181910⟩, True.intro⟩, True.intro⟩, step181911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175580 : Forces 14 118 16 [1,3,0,10,13,8,15,6,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175581 : Forces 14 118 16 [1,3,0,10,13,8,0,6,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step164901 : Forces 14 118 15 [1,3,0,10,13,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175580⟩, True.intro⟩, True.intro⟩, step175581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139535 : Forces 14 118 14 [1,3,0,10,13,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164901
  decide +kernel

theorem step175582 : Forces 14 118 16 [1,3,0,10,0,8,13,6,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175583 : Forces 14 118 16 [1,3,15,10,0,8,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step181912 : Forces 14 118 17 [1,3,0,10,15,8,13,6,11,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181913 : Forces 14 118 17 [1,3,16,10,15,8,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step181914 : Forces 14 118 17 [1,3,0,10,15,8,13,6,11,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175584 : Forces 14 118 16 [1,3,0,10,15,8,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step181912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175585 : Forces 14 118 16 [1,3,0,10,0,8,13,6,11,15,5,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step164902 : Forces 14 118 15 [1,3,0,10,0,8,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175583⟩, True.intro⟩, step175584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139536 : Forces 14 118 14 [1,3,0,10,0,8,13,6,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164902
  decide +kernel

theorem step139537 : Forces 14 118 14 [1,3,0,10,0,8,0,6,11,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98498 : Forces 14 118 13 [1,3,0,10,0,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139534⟩, True.intro⟩, step139535⟩, True.intro⟩, step139536⟩, True.intro⟩, True.intro⟩, step139537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57513 : Forces 14 118 12 [1,3,0,10,0,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98498
  decide +kernel

theorem step57514 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step31219 : Forces 14 118 11 [1,3,0,10,0,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57510⟩, True.intro⟩, step57511⟩, True.intro⟩, step57512⟩, True.intro⟩, step57513⟩, step57514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57515 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step57516 : Forces 14 118 12 [1,3,11,0,10,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139538 : Forces 14 118 14 [1,3,0,11,10,8,0,6,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139539 : Forces 14 118 14 [1,3,13,11,10,8,0,6,0,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x65325282239cc),(1,p 0x154c94a041ce),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step139540 : Forces 14 118 14 [1,3,0,11,10,8,13,6,0,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step175586 : Forces 14 118 16 [1,3,0,11,10,8,0,6,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175587 : Forces 14 118 16 [1,3,15,11,10,8,0,6,13,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175588 : Forces 14 118 16 [1,3,0,11,10,8,15,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step175589 : Forces 14 118 16 [1,3,0,11,10,8,0,6,13,15,5,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step164903 : Forces 14 118 15 [1,3,0,11,10,8,0,6,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175588⟩, True.intro⟩, True.intro⟩, step175589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139541 : Forces 14 118 14 [1,3,0,11,10,8,0,6,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164903
  decide +kernel

theorem step139542 : Forces 14 118 14 [1,3,0,11,10,8,0,6,0,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98499 : Forces 14 118 13 [1,3,0,11,10,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139540⟩, True.intro⟩, step139541⟩, step139542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57517 : Forces 14 118 12 [1,3,0,11,10,8,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98499
  decide +kernel

theorem step57518 : Forces 14 118 12 [1,3,0,0,10,8,11,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step139543 : Forces 14 118 14 [1,3,0,0,10,8,0,6,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139544 : Forces 14 118 14 [1,3,13,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175590 : Forces 14 118 16 [1,3,0,13,10,8,0,6,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175591 : Forces 14 118 16 [1,3,15,13,10,8,0,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step175592 : Forces 14 118 16 [1,3,0,13,10,8,15,6,11,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175593 : Forces 14 118 16 [1,3,0,13,10,8,0,6,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step164904 : Forces 14 118 15 [1,3,0,13,10,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175592⟩, True.intro⟩, True.intro⟩, step175593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139545 : Forces 14 118 14 [1,3,0,13,10,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164904
  decide +kernel

theorem step139546 : Forces 14 118 14 [1,3,0,0,10,8,13,6,11,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x1b354916a40d24418820c2),(1111,p 0x16a5091c318818c2),(2222,p 0x2108)] ?_
  decide +kernel

theorem step139547 : Forces 14 118 14 [1,3,0,0,10,8,0,6,11,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98500 : Forces 14 118 13 [1,3,0,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139544⟩, step139545⟩, True.intro⟩, True.intro⟩, step139546⟩, True.intro⟩, True.intro⟩, step139547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57519 : Forces 14 118 12 [1,3,0,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98500
  decide +kernel

theorem step57520 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,11,5,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x5ca4a088e730b1c318818c2),(2222,p 0x4c94a088e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step31220 : Forces 14 118 11 [1,3,0,0,10,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57516⟩, step57517⟩, True.intro⟩, True.intro⟩, step57518⟩, True.intro⟩, step57519⟩, step57520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31221 : Forces 14 118 11 [1,3,0,0,0,8,10,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(769,p 0x36b94940949c4a4c3cd24418820c2),(1539,p 0xba64a5034b1c318818c2),(769,p 0x174c94a069218c6)] ?_
  decide +kernel

theorem step57521 : Forces 14 118 12 [1,3,0,0,0,8,0,6,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57522 : Forces 14 118 12 [1,3,11,0,0,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139548 : Forces 14 118 14 [1,3,0,11,0,8,0,6,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139549 : Forces 14 118 14 [1,3,13,11,0,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step175594 : Forces 14 118 16 [1,3,0,11,13,8,0,6,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175595 : Forces 14 118 16 [1,3,15,11,13,8,0,6,10,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step175596 : Forces 14 118 16 [1,3,0,11,13,8,15,6,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175597 : Forces 14 118 16 [1,3,0,11,13,8,0,6,10,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step164905 : Forces 14 118 15 [1,3,0,11,13,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175596⟩, True.intro⟩, True.intro⟩, step175597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139550 : Forces 14 118 14 [1,3,0,11,13,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164905
  decide +kernel

theorem step175598 : Forces 14 118 16 [1,3,0,11,0,8,13,6,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175599 : Forces 14 118 16 [1,3,15,11,0,8,13,6,10,0,5,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step185390 : Forces 14 118 18 [1,3,0,11,15,8,13,6,10,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185391 : Forces 14 118 18 [1,3,17,11,15,8,13,6,10,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step185392 : Forces 14 118 18 [1,3,0,11,15,8,13,6,10,17,5,7,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step181915 : Forces 14 118 17 [1,3,0,11,15,8,13,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step185390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175600 : Forces 14 118 16 [1,3,0,11,15,8,13,6,10,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181915
  decide +kernel

theorem step175601 : Forces 14 118 16 [1,3,0,11,0,8,13,6,10,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164906 : Forces 14 118 15 [1,3,0,11,0,8,13,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175599⟩, True.intro⟩, step175600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139551 : Forces 14 118 14 [1,3,0,11,0,8,13,6,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164906
  decide +kernel

theorem step139552 : Forces 14 118 14 [1,3,0,11,0,8,0,6,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98501 : Forces 14 118 13 [1,3,0,11,0,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139549⟩, True.intro⟩, step139550⟩, True.intro⟩, step139551⟩, True.intro⟩, True.intro⟩, step139552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57523 : Forces 14 118 12 [1,3,0,11,0,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98501
  decide +kernel

theorem step139553 : Forces 14 118 14 [1,3,0,0,11,8,0,6,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139554 : Forces 14 118 14 [1,3,13,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step175602 : Forces 14 118 16 [1,3,0,13,11,8,0,6,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175603 : Forces 14 118 16 [1,3,15,13,11,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step185393 : Forces 14 118 18 [1,3,0,13,11,8,15,6,10,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185394 : Forces 14 118 18 [1,3,17,13,11,8,15,6,10,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185395 : Forces 14 118 18 [1,3,0,13,11,8,15,6,10,17,5,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step181916 : Forces 14 118 17 [1,3,0,13,11,8,15,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step185393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175604 : Forces 14 118 16 [1,3,0,13,11,8,15,6,10,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181916
  decide +kernel

theorem step175605 : Forces 14 118 16 [1,3,0,13,11,8,0,6,10,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step164907 : Forces 14 118 15 [1,3,0,13,11,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175604⟩, True.intro⟩, True.intro⟩, step175605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139555 : Forces 14 118 14 [1,3,0,13,11,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164907
  decide +kernel

theorem step139556 : Forces 14 118 14 [1,3,0,0,11,8,13,6,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step139557 : Forces 14 118 14 [1,3,0,0,11,8,0,6,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step98502 : Forces 14 118 13 [1,3,0,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139554⟩, step139555⟩, True.intro⟩, True.intro⟩, step139556⟩, True.intro⟩, True.intro⟩, step139557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57524 : Forces 14 118 12 [1,3,0,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98502
  decide +kernel

theorem step57525 : Forces 14 118 12 [1,3,0,0,0,8,11,6,10,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x6cd5245a9044f24418820c2),(1111,p 0x5a943491c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step57526 : Forces 14 118 12 [1,3,0,0,0,8,0,6,10,11,5,7,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step31222 : Forces 14 118 11 [1,3,0,0,0,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57522⟩, step57523⟩, step57524⟩, True.intro⟩, step57525⟩, True.intro⟩, True.intro⟩, step57526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31223 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step17085 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31218⟩, step31219⟩, step31220⟩, True.intro⟩, step31221⟩, True.intro⟩, step31222⟩, step31223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8304 : Forces 14 118 9 [1,3,0,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17085
  decide +kernel

theorem step8305 : Forces 14 118 9 [1,3,0,0,0,0,8,6,0,0,5,7,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step8306 : Forces 14 118 9 [1,3,0,0,0,0,0,6,8,0,5,7,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step8307 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,8,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step3453 : Forces 14 118 8 [1,3,0,0,0,0,0,0,6,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3454 : Forces 14 118 8 [1,3,7,0,0,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(161,p 0x366b166cd524baa9a668c41862083102),(323,p 0x366b166cd524ba69a268c41852082902),(645,p 0x366b165cb5249a679e58841842082102),(806,p 0xd9ac59729492689e6922106),(162,p 0x358c2679a294a)] ?_
  decide +kernel

end Pure14L118
