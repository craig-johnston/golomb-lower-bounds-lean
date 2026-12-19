import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22543 : Forces 14 118 10 [3,1,0,0,0,0,6,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step22544 : Forces 14 118 10 [3,1,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step42583 : Forces 14 118 11 [3,1,0,9,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42584 : Forces 14 118 11 [3,1,10,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0x36dae520e4d11ca40c51852882942),(62,p 0x36baa4a0e4511ca40a51852882942),(27,p 0x36baa4a0e44f18a40a51852882942),(418,p 0x6d754941c89e3148),(27,p 0x6d74c941c79e3148),(10,p 0x6534c841c79a3148),(99,p 0x5d34c841c79a2948),(275,p 0x154d321071e314a),(89,p 0x154d321071a314a),(10,p 0x154d121071a294a),(179,p 0x1321081a294a)] ?_
  decide +kernel

theorem step81344 : Forces 14 118 12 [3,1,0,9,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step81345 : Forces 14 118 12 [3,1,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81346 : Forces 14 118 12 [3,1,0,9,10,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdb6a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step129434 : Forces 14 118 13 [3,1,0,9,10,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129435 : Forces 14 118 13 [3,1,12,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129436 : Forces 14 118 13 [3,1,0,9,10,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step172743 : Forces 14 118 15 [3,1,0,9,10,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172744 : Forces 14 118 15 [3,1,14,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184661 : Forces 14 118 17 [3,1,0,9,10,14,6,11,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184662 : Forces 14 118 17 [3,1,16,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step184663 : Forces 14 118 17 [3,1,0,9,10,14,6,11,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180353 : Forces 14 118 16 [3,1,0,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step184661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172745 : Forces 14 118 15 [3,1,0,9,10,14,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180353
  decide +kernel

theorem step172746 : Forces 14 118 15 [3,1,0,9,10,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step158891 : Forces 14 118 14 [3,1,0,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172744⟩, True.intro⟩, True.intro⟩, step172745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129437 : Forces 14 118 13 [3,1,0,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158891
  decide +kernel

theorem step129438 : Forces 14 118 13 [3,1,0,9,10,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81347 : Forces 14 118 12 [3,1,0,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129435⟩, True.intro⟩, True.intro⟩, step129436⟩, True.intro⟩, True.intro⟩, step129437⟩, step129438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81348 : Forces 14 118 12 [3,1,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81349 : Forces 14 118 12 [3,1,0,9,10,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step42585 : Forces 14 118 11 [3,1,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81345⟩, True.intro⟩, True.intro⟩, step81346⟩, True.intro⟩, step81347⟩, step81348⟩, step81349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42586 : Forces 14 118 11 [3,1,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36aa64a0e21061e314824418820c2),(1666,p 0x154c8420294a)] ?_
  decide +kernel

theorem step81350 : Forces 14 118 12 [3,1,0,9,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step81351 : Forces 14 118 12 [3,1,11,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129439 : Forces 14 118 13 [3,1,0,9,11,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129440 : Forces 14 118 13 [3,1,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129441 : Forces 14 118 13 [3,1,0,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step172747 : Forces 14 118 15 [3,1,0,9,11,0,6,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172748 : Forces 14 118 15 [3,1,14,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172749 : Forces 14 118 15 [3,1,0,9,11,14,6,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172750 : Forces 14 118 15 [3,1,0,9,11,0,6,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step158892 : Forces 14 118 14 [3,1,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172748⟩, True.intro⟩, True.intro⟩, step172749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129442 : Forces 14 118 13 [3,1,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158892
  decide +kernel

theorem step129443 : Forces 14 118 13 [3,1,0,9,11,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81352 : Forces 14 118 12 [3,1,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129440⟩, True.intro⟩, True.intro⟩, step129441⟩, True.intro⟩, True.intro⟩, step129442⟩, step129443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81353 : Forces 14 118 12 [3,1,0,9,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step129444 : Forces 14 118 13 [3,1,0,9,0,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129445 : Forces 14 118 13 [3,1,12,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129446 : Forces 14 118 13 [3,1,0,9,12,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129447 : Forces 14 118 13 [3,1,0,9,0,12,6,10,11,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9229481e314824418820c2),(834,p 0x1b29491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step129448 : Forces 14 118 13 [3,1,0,9,0,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step81354 : Forces 14 118 12 [3,1,0,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129445⟩, True.intro⟩, step129446⟩, step129447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81355 : Forces 14 118 12 [3,1,0,9,0,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step42587 : Forces 14 118 11 [3,1,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81351⟩, True.intro⟩, step81352⟩, step81353⟩, True.intro⟩, True.intro⟩, step81354⟩, step81355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81356 : Forces 14 118 12 [3,1,0,9,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81357 : Forces 14 118 12 [3,1,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129449 : Forces 14 118 13 [3,1,0,9,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129450 : Forces 14 118 13 [3,1,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129451 : Forces 14 118 13 [3,1,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step172751 : Forces 14 118 15 [3,1,0,9,11,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172752 : Forces 14 118 15 [3,1,14,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172753 : Forces 14 118 15 [3,1,0,9,11,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172754 : Forces 14 118 15 [3,1,0,9,11,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step158893 : Forces 14 118 14 [3,1,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172752⟩, True.intro⟩, True.intro⟩, step172753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129452 : Forces 14 118 13 [3,1,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158893
  decide +kernel

theorem step129453 : Forces 14 118 13 [3,1,0,9,11,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81358 : Forces 14 118 12 [3,1,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129450⟩, True.intro⟩, True.intro⟩, step129451⟩, True.intro⟩, step129452⟩, True.intro⟩, step129453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81359 : Forces 14 118 12 [3,1,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step129454 : Forces 14 118 13 [3,1,0,9,0,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129455 : Forces 14 118 13 [3,1,12,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129456 : Forces 14 118 13 [3,1,0,9,12,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129457 : Forces 14 118 13 [3,1,0,9,0,12,6,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step129458 : Forces 14 118 13 [3,1,0,9,0,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step81360 : Forces 14 118 12 [3,1,0,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129455⟩, True.intro⟩, step129456⟩, step129457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81361 : Forces 14 118 12 [3,1,0,9,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42588 : Forces 14 118 11 [3,1,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81357⟩, True.intro⟩, step81358⟩, step81359⟩, True.intro⟩, step81360⟩, True.intro⟩, step81361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42589 : Forces 14 118 11 [3,1,0,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a239482c518828c2),(357,p 0x154c941c89e294824418820c2),(358,p 0x154c941c89e294824318818c2)] ?_
  decide +kernel

theorem step22545 : Forces 14 118 10 [3,1,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42584⟩, True.intro⟩, step42585⟩, step42586⟩, True.intro⟩, step42587⟩, step42588⟩, step42589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42590 : Forces 14 118 11 [3,1,0,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42591 : Forces 14 118 11 [3,1,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x36daa4a0e44731468a41852082902),(294,p 0x36ba64a0e3c731458a41852082102),(294,p 0x1b55321071e318a2c420c2104),(1471,p 0x2a9a6420e3c63142108)] ?_
  decide +kernel

theorem step81362 : Forces 14 118 12 [3,1,0,10,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step81363 : Forces 14 118 12 [3,1,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81364 : Forces 14 118 12 [3,1,0,10,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdb6a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step129459 : Forces 14 118 13 [3,1,0,10,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129460 : Forces 14 118 13 [3,1,12,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129461 : Forces 14 118 13 [3,1,0,10,9,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step172755 : Forces 14 118 15 [3,1,0,10,9,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172756 : Forces 14 118 15 [3,1,14,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172757 : Forces 14 118 15 [3,1,0,10,9,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step172758 : Forces 14 118 15 [3,1,0,10,9,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step158894 : Forces 14 118 14 [3,1,0,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172756⟩, True.intro⟩, True.intro⟩, step172757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129462 : Forces 14 118 13 [3,1,0,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158894
  decide +kernel

theorem step129463 : Forces 14 118 13 [3,1,0,10,9,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10001 [(769,p 0x6ca4a0524e4c831439882c518828c2),(385,p 0x5ca4a04a4e44831439882c518820c2)] ?_
  decide +kernel

theorem step81365 : Forces 14 118 12 [3,1,0,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129460⟩, True.intro⟩, True.intro⟩, step129461⟩, True.intro⟩, True.intro⟩, step129462⟩, step129463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81366 : Forces 14 118 12 [3,1,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81367 : Forces 14 118 12 [3,1,0,10,9,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step42592 : Forces 14 118 11 [3,1,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81363⟩, True.intro⟩, True.intro⟩, step81364⟩, True.intro⟩, step81365⟩, step81366⟩, step81367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42593 : Forces 14 118 11 [3,1,0,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x36daa4a0e250610828f2c518828c2),(222,p 0xdaa990838b1c318818c2),(1111,p 0xba6990838b1c318818c2),(667,p 0x154c84202108)] ?_
  decide +kernel

theorem step81368 : Forces 14 118 12 [3,1,0,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81369 : Forces 14 118 12 [3,1,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129464 : Forces 14 118 13 [3,1,0,11,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129465 : Forces 14 118 13 [3,1,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129466 : Forces 14 118 13 [3,1,0,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step172759 : Forces 14 118 15 [3,1,0,11,9,0,6,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172760 : Forces 14 118 15 [3,1,14,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172761 : Forces 14 118 15 [3,1,0,11,9,14,6,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172762 : Forces 14 118 15 [3,1,0,11,9,0,6,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step158895 : Forces 14 118 14 [3,1,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172760⟩, True.intro⟩, True.intro⟩, step172761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129467 : Forces 14 118 13 [3,1,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158895
  decide +kernel

theorem step129468 : Forces 14 118 13 [3,1,0,11,9,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81370 : Forces 14 118 12 [3,1,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129465⟩, True.intro⟩, True.intro⟩, step129466⟩, True.intro⟩, True.intro⟩, step129467⟩, step129468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81371 : Forces 14 118 12 [3,1,0,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cb4a0524e25261292912c518828c2),(208,p 0x36a92940b1c318818c2),(1875,p 0x2e992940b1c318818c2),(625,p 0x5494a42908)] ?_
  decide +kernel

theorem step129469 : Forces 14 118 13 [3,1,0,0,9,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step129470 : Forces 14 118 13 [3,1,12,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129471 : Forces 14 118 13 [3,1,0,12,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129472 : Forces 14 118 13 [3,1,0,0,9,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129473 : Forces 14 118 13 [3,1,0,0,9,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step81372 : Forces 14 118 12 [3,1,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129470⟩, step129471⟩, True.intro⟩, step129472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81373 : Forces 14 118 12 [3,1,0,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c990628f2c518828c2),(1053,p 0xa92940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42594 : Forces 14 118 11 [3,1,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81369⟩, step81370⟩, True.intro⟩, step81371⟩, True.intro⟩, True.intro⟩, step81372⟩, step81373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81374 : Forces 14 118 12 [3,1,0,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81375 : Forces 14 118 12 [3,1,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129474 : Forces 14 118 13 [3,1,0,11,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129475 : Forces 14 118 13 [3,1,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129476 : Forces 14 118 13 [3,1,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step172763 : Forces 14 118 15 [3,1,0,11,9,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172764 : Forces 14 118 15 [3,1,14,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172765 : Forces 14 118 15 [3,1,0,11,9,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172766 : Forces 14 118 15 [3,1,0,11,9,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step158896 : Forces 14 118 14 [3,1,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172764⟩, True.intro⟩, True.intro⟩, step172765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129477 : Forces 14 118 13 [3,1,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158896
  decide +kernel

theorem step129478 : Forces 14 118 13 [3,1,0,11,9,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81376 : Forces 14 118 12 [3,1,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129475⟩, True.intro⟩, True.intro⟩, step129476⟩, True.intro⟩, step129477⟩, True.intro⟩, step129478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129479 : Forces 14 118 13 [3,1,0,0,9,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129480 : Forces 14 118 13 [3,1,12,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129481 : Forces 14 118 13 [3,1,0,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step129482 : Forces 14 118 13 [3,1,0,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine priced 10000 [(2222,p 0xc94a48b1c318818c2),(1111,p 0x14a5091c318818c2),(4445,p 0x2108)] ?_
  decide +kernel

theorem step129483 : Forces 14 118 13 [3,1,0,0,9,11,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step81377 : Forces 14 118 12 [3,1,0,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129480⟩, step129481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129482⟩, True.intro⟩, step129483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129484 : Forces 14 118 13 [3,1,0,0,9,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step129485 : Forces 14 118 13 [3,1,12,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129486 : Forces 14 118 13 [3,1,0,12,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129487 : Forces 14 118 13 [3,1,0,0,9,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129488 : Forces 14 118 13 [3,1,0,0,9,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step81378 : Forces 14 118 12 [3,1,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129485⟩, step129486⟩, True.intro⟩, step129487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81379 : Forces 14 118 12 [3,1,0,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42595 : Forces 14 118 11 [3,1,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81375⟩, step81376⟩, True.intro⟩, step81377⟩, True.intro⟩, step81378⟩, True.intro⟩, step81379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42596 : Forces 14 118 11 [3,1,0,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f2c518828c2),(357,p 0x154c941c88e628b24418820c2),(358,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step22546 : Forces 14 118 10 [3,1,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42591⟩, step42592⟩, True.intro⟩, step42593⟩, True.intro⟩, step42594⟩, step42595⟩, step42596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22547 : Forces 14 118 10 [3,1,0,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step22548 : Forces 14 118 10 [3,1,0,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step42597 : Forces 14 118 11 [3,1,0,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step42598 : Forces 14 118 11 [3,1,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082902),(1,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step81380 : Forces 14 118 12 [3,1,0,10,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81381 : Forces 14 118 12 [3,1,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129489 : Forces 14 118 13 [3,1,0,10,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129490 : Forces 14 118 13 [3,1,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129491 : Forces 14 118 13 [3,1,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step129492 : Forces 14 118 13 [3,1,0,10,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129493 : Forces 14 118 13 [3,1,0,10,11,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step81382 : Forces 14 118 12 [3,1,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129490⟩, True.intro⟩, True.intro⟩, step129491⟩, True.intro⟩, step129492⟩, True.intro⟩, step129493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81383 : Forces 14 118 12 [3,1,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step129494 : Forces 14 118 13 [3,1,0,10,0,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129495 : Forces 14 118 13 [3,1,12,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172767 : Forces 14 118 15 [3,1,0,10,12,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172768 : Forces 14 118 15 [3,1,14,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172769 : Forces 14 118 15 [3,1,0,10,12,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172770 : Forces 14 118 15 [3,1,0,10,12,0,6,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158897 : Forces 14 118 14 [3,1,0,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172768⟩, True.intro⟩, True.intro⟩, step172769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129496 : Forces 14 118 13 [3,1,0,10,12,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158897
  decide +kernel

theorem step172771 : Forces 14 118 15 [3,1,0,10,0,12,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172772 : Forces 14 118 15 [3,1,14,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172773 : Forces 14 118 15 [3,1,0,10,14,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step172774 : Forces 14 118 15 [3,1,0,10,0,12,6,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step158898 : Forces 14 118 14 [3,1,0,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172772⟩, True.intro⟩, step172773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129497 : Forces 14 118 13 [3,1,0,10,0,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158898
  decide +kernel

theorem step129498 : Forces 14 118 13 [3,1,0,10,0,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81384 : Forces 14 118 12 [3,1,0,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129495⟩, True.intro⟩, step129496⟩, step129497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81385 : Forces 14 118 12 [3,1,0,10,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42599 : Forces 14 118 11 [3,1,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81381⟩, True.intro⟩, step81382⟩, step81383⟩, True.intro⟩, step81384⟩, True.intro⟩, step81385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81386 : Forces 14 118 12 [3,1,0,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81387 : Forces 14 118 12 [3,1,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129499 : Forces 14 118 13 [3,1,0,11,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129500 : Forces 14 118 13 [3,1,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129501 : Forces 14 118 13 [3,1,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step129502 : Forces 14 118 13 [3,1,0,11,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129503 : Forces 14 118 13 [3,1,0,11,10,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step81388 : Forces 14 118 12 [3,1,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129500⟩, True.intro⟩, True.intro⟩, step129501⟩, True.intro⟩, step129502⟩, True.intro⟩, step129503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129504 : Forces 14 118 13 [3,1,0,0,10,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129505 : Forces 14 118 13 [3,1,12,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172775 : Forces 14 118 15 [3,1,0,12,10,11,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172776 : Forces 14 118 15 [3,1,14,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184664 : Forces 14 118 17 [3,1,0,12,10,11,6,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184665 : Forces 14 118 17 [3,1,16,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step184666 : Forces 14 118 17 [3,1,0,12,10,11,6,14,9,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180354 : Forces 14 118 16 [3,1,0,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step184664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172777 : Forces 14 118 15 [3,1,0,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180354
  decide +kernel

theorem step172778 : Forces 14 118 15 [3,1,0,12,10,11,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step158899 : Forces 14 118 14 [3,1,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172777⟩, True.intro⟩, step172778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129506 : Forces 14 118 13 [3,1,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158899
  decide +kernel

theorem step129507 : Forces 14 118 13 [3,1,0,0,10,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129508 : Forces 14 118 13 [3,1,0,0,10,11,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step81389 : Forces 14 118 12 [3,1,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129505⟩, step129506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129507⟩, True.intro⟩, step129508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129509 : Forces 14 118 13 [3,1,0,0,10,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step129510 : Forces 14 118 13 [3,1,12,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172779 : Forces 14 118 15 [3,1,0,12,10,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172780 : Forces 14 118 15 [3,1,14,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172781 : Forces 14 118 15 [3,1,0,12,10,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172782 : Forces 14 118 15 [3,1,0,12,10,0,6,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158900 : Forces 14 118 14 [3,1,0,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172780⟩, True.intro⟩, True.intro⟩, step172781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129511 : Forces 14 118 13 [3,1,0,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158900
  decide +kernel

theorem step129512 : Forces 14 118 13 [3,1,0,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine priced 10000 [(2222,p 0xc94a48b1c318818c2),(1111,p 0x14a5091c318818c2),(4445,p 0x2108)] ?_
  decide +kernel

theorem step129513 : Forces 14 118 13 [3,1,0,0,10,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81390 : Forces 14 118 12 [3,1,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129510⟩, step129511⟩, True.intro⟩, step129512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81391 : Forces 14 118 12 [3,1,0,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42600 : Forces 14 118 11 [3,1,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81387⟩, step81388⟩, True.intro⟩, step81389⟩, True.intro⟩, step81390⟩, True.intro⟩, step81391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81392 : Forces 14 118 12 [3,1,0,0,0,10,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step81393 : Forces 14 118 12 [3,1,11,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81394 : Forces 14 118 12 [3,1,0,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step129514 : Forces 14 118 13 [3,1,0,0,11,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129515 : Forces 14 118 13 [3,1,12,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172783 : Forces 14 118 15 [3,1,0,12,11,10,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172784 : Forces 14 118 15 [3,1,14,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172785 : Forces 14 118 15 [3,1,0,12,11,10,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step172786 : Forces 14 118 15 [3,1,0,12,11,10,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step158901 : Forces 14 118 14 [3,1,0,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172785⟩, True.intro⟩, step172786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129516 : Forces 14 118 13 [3,1,0,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158901
  decide +kernel

theorem step129517 : Forces 14 118 13 [3,1,0,0,11,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129518 : Forces 14 118 13 [3,1,0,0,11,10,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step81395 : Forces 14 118 12 [3,1,0,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129515⟩, step129516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129517⟩, True.intro⟩, step129518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81396 : Forces 14 118 12 [3,1,0,0,0,10,6,11,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step81397 : Forces 14 118 12 [3,1,0,0,0,10,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42601 : Forces 14 118 11 [3,1,0,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81393⟩, step81394⟩, step81395⟩, True.intro⟩, True.intro⟩, step81396⟩, True.intro⟩, step81397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42602 : Forces 14 118 11 [3,1,0,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0x366a922d4814a39344f2c518828c2),(1539,p 0xa52879648e18c4),(769,p 0x162108)] ?_
  decide +kernel

theorem step42603 : Forces 14 118 11 [3,1,0,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step22549 : Forces 14 118 10 [3,1,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42598⟩, step42599⟩, step42600⟩, step42601⟩, True.intro⟩, step42602⟩, True.intro⟩, step42603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22550 : Forces 14 118 10 [3,1,0,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step12148 : Forces 14 118 9 [3,1,0,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22544⟩, step22545⟩, step22546⟩, step22547⟩, True.intro⟩, step22548⟩, step22549⟩, step22550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12149 : Forces 14 118 9 [3,1,0,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12150 : Forces 14 118 9 [3,1,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1b6d72928268a268a41852082902),(384,p 0x1b6d729282689e68a41852082102),(385,p 0x1b6d529282289a58841842082102),(384,p 0x1b55325282279a2108),(1154,p 0x175532528226962108),(770,p 0x1525291a294a)] ?_
  decide +kernel

theorem step22551 : Forces 14 118 10 [3,1,0,8,0,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step22552 : Forces 14 118 10 [3,1,9,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 5001 [(111,p 0xdb6a9494154d11ca40c51852882942),(667,p 0x36daa52504d13462902946),(111,p 0x36aaa4a504d13452902946),(111,p 0x94a4318c)] ?_
  decide +kernel

end Pure14L118
