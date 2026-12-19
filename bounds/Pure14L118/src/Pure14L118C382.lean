import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8252 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step8253 : Forces 14 118 9 [1,3,8,0,0,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step31098 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31099 : Forces 14 118 11 [1,3,10,8,0,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57358 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57359 : Forces 14 118 12 [1,3,11,8,10,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57360 : Forces 14 118 12 [1,3,0,8,10,11,6,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step139333 : Forces 14 118 14 [1,3,0,8,10,0,6,11,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139334 : Forces 14 118 14 [1,3,13,8,10,0,6,11,0,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139335 : Forces 14 118 14 [1,3,0,8,10,13,6,11,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step175430 : Forces 14 118 16 [1,3,0,8,10,0,6,11,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175431 : Forces 14 118 16 [1,3,15,8,10,0,6,11,13,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step181848 : Forces 14 118 17 [1,3,0,8,10,15,6,11,13,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181849 : Forces 14 118 17 [1,3,16,8,10,15,6,11,13,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step181850 : Forces 14 118 17 [1,3,0,8,10,15,6,11,13,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175432 : Forces 14 118 16 [1,3,0,8,10,15,6,11,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step181848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175433 : Forces 14 118 16 [1,3,0,8,10,0,6,11,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step164814 : Forces 14 118 15 [1,3,0,8,10,0,6,11,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175431⟩, True.intro⟩, True.intro⟩, step175432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139336 : Forces 14 118 14 [1,3,0,8,10,0,6,11,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164814
  decide +kernel

theorem step139337 : Forces 14 118 14 [1,3,0,8,10,0,6,11,0,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98366 : Forces 14 118 13 [1,3,0,8,10,0,6,11,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139334⟩, True.intro⟩, True.intro⟩, step139335⟩, True.intro⟩, True.intro⟩, step139336⟩, step139337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57361 : Forces 14 118 12 [1,3,0,8,10,0,6,11,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98366
  decide +kernel

theorem step139338 : Forces 14 118 14 [1,3,0,8,10,0,6,0,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139339 : Forces 14 118 14 [1,3,13,8,10,0,6,0,11,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139340 : Forces 14 118 14 [1,3,0,8,10,13,6,0,11,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step175434 : Forces 14 118 16 [1,3,0,8,10,0,6,13,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175435 : Forces 14 118 16 [1,3,15,8,10,0,6,13,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step181851 : Forces 14 118 17 [1,3,0,8,10,15,6,13,11,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181852 : Forces 14 118 17 [1,3,16,8,10,15,6,13,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step181853 : Forces 14 118 17 [1,3,0,8,10,15,6,13,11,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175436 : Forces 14 118 16 [1,3,0,8,10,15,6,13,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step181851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175437 : Forces 14 118 16 [1,3,0,8,10,0,6,13,11,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164815 : Forces 14 118 15 [1,3,0,8,10,0,6,13,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175435⟩, True.intro⟩, True.intro⟩, step175436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139341 : Forces 14 118 14 [1,3,0,8,10,0,6,13,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164815
  decide +kernel

theorem step139342 : Forces 14 118 14 [1,3,0,8,10,0,6,0,11,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98367 : Forces 14 118 13 [1,3,0,8,10,0,6,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139339⟩, True.intro⟩, True.intro⟩, step139340⟩, True.intro⟩, step139341⟩, True.intro⟩, step139342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57362 : Forces 14 118 12 [1,3,0,8,10,0,6,0,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98367
  decide +kernel

theorem step57363 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,11,5,7,2] [] Required := by
  refine priced 10002 [(476,p 0xdae520e44831439882c518828c2),(953,p 0xba64a0e447314318824418820c2),(476,p 0x1344841c318c)] ?_
  decide +kernel

theorem step31100 : Forces 14 118 11 [1,3,0,8,10,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57359⟩, True.intro⟩, True.intro⟩, step57360⟩, True.intro⟩, step57361⟩, step57362⟩, step57363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31101 : Forces 14 118 11 [1,3,0,8,0,10,6,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x36ba64a0e21061e394824418820c2),(1428,p 0xaa6890838529418c6)] ?_
  decide +kernel

theorem step57364 : Forces 14 118 12 [1,3,0,8,0,0,6,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step57365 : Forces 14 118 12 [1,3,11,8,0,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139343 : Forces 14 118 14 [1,3,0,8,11,0,6,10,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139344 : Forces 14 118 14 [1,3,13,8,11,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step139345 : Forces 14 118 14 [1,3,0,8,11,13,6,10,0,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step175438 : Forces 14 118 16 [1,3,0,8,11,0,6,10,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175439 : Forces 14 118 16 [1,3,15,8,11,0,6,10,13,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step185370 : Forces 14 118 18 [1,3,0,8,11,15,6,10,13,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185371 : Forces 14 118 18 [1,3,17,8,11,15,6,10,13,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step185372 : Forces 14 118 18 [1,3,0,8,11,15,6,10,13,17,5,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step181854 : Forces 14 118 17 [1,3,0,8,11,15,6,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step185370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175440 : Forces 14 118 16 [1,3,0,8,11,15,6,10,13,0,5,7,2] [] Required := by
  refine advance 6 8 ?_ step181854
  decide +kernel

theorem step175441 : Forces 14 118 16 [1,3,0,8,11,0,6,10,13,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164816 : Forces 14 118 15 [1,3,0,8,11,0,6,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175439⟩, True.intro⟩, True.intro⟩, step175440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139346 : Forces 14 118 14 [1,3,0,8,11,0,6,10,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164816
  decide +kernel

theorem step139347 : Forces 14 118 14 [1,3,0,8,11,0,6,10,0,13,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step98368 : Forces 14 118 13 [1,3,0,8,11,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139344⟩, True.intro⟩, True.intro⟩, step139345⟩, True.intro⟩, True.intro⟩, step139346⟩, step139347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57366 : Forces 14 118 12 [1,3,0,8,11,0,6,10,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98368
  decide +kernel

theorem step57367 : Forces 14 118 12 [1,3,0,8,0,11,6,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139348 : Forces 14 118 14 [1,3,0,8,0,0,6,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139349 : Forces 14 118 14 [1,3,13,8,0,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step139350 : Forces 14 118 14 [1,3,0,8,13,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139351 : Forces 14 118 14 [1,3,0,8,0,13,6,10,11,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step139352 : Forces 14 118 14 [1,3,0,8,0,0,6,10,11,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98369 : Forces 14 118 13 [1,3,0,8,0,0,6,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139349⟩, True.intro⟩, step139350⟩, step139351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57368 : Forces 14 118 12 [1,3,0,8,0,0,6,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98369
  decide +kernel

theorem step57369 : Forces 14 118 12 [1,3,0,8,0,0,6,10,0,11,5,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step31102 : Forces 14 118 11 [1,3,0,8,0,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57365⟩, True.intro⟩, step57366⟩, step57367⟩, True.intro⟩, True.intro⟩, step57368⟩, step57369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57370 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57371 : Forces 14 118 12 [1,3,11,8,0,0,6,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139353 : Forces 14 118 14 [1,3,0,8,11,0,6,0,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139354 : Forces 14 118 14 [1,3,13,8,11,0,6,0,10,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139355 : Forces 14 118 14 [1,3,0,8,11,13,6,0,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step139356 : Forces 14 118 14 [1,3,0,8,11,0,6,13,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139357 : Forces 14 118 14 [1,3,0,8,11,0,6,0,10,13,5,7,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step98370 : Forces 14 118 13 [1,3,0,8,11,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139354⟩, True.intro⟩, True.intro⟩, step139355⟩, True.intro⟩, step139356⟩, True.intro⟩, step139357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57372 : Forces 14 118 12 [1,3,0,8,11,0,6,0,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98370
  decide +kernel

theorem step57373 : Forces 14 118 12 [1,3,0,8,0,11,6,0,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139358 : Forces 14 118 14 [1,3,0,8,0,0,6,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139359 : Forces 14 118 14 [1,3,13,8,0,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step139360 : Forces 14 118 14 [1,3,0,8,13,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139361 : Forces 14 118 14 [1,3,0,8,0,13,6,11,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step139362 : Forces 14 118 14 [1,3,0,8,0,0,6,11,10,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98371 : Forces 14 118 13 [1,3,0,8,0,0,6,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139359⟩, True.intro⟩, step139360⟩, step139361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57374 : Forces 14 118 12 [1,3,0,8,0,0,6,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98371
  decide +kernel

theorem step57375 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31103 : Forces 14 118 11 [1,3,0,8,0,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57371⟩, True.intro⟩, step57372⟩, step57373⟩, True.intro⟩, step57374⟩, True.intro⟩, step57375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31104 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,10,5,7,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step16975 : Forces 14 118 10 [1,3,0,8,0,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31099⟩, True.intro⟩, step31100⟩, step31101⟩, True.intro⟩, step31102⟩, step31103⟩, step31104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8254 : Forces 14 118 9 [1,3,0,8,0,0,6,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16975
  decide +kernel

theorem step31105 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31106 : Forces 14 118 11 [1,3,10,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57376 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57377 : Forces 14 118 12 [1,3,11,10,8,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57378 : Forces 14 118 12 [1,3,0,10,8,11,6,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step139363 : Forces 14 118 14 [1,3,0,10,8,0,6,11,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139364 : Forces 14 118 14 [1,3,13,10,8,0,6,11,0,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139365 : Forces 14 118 14 [1,3,0,10,8,13,6,11,0,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e4a521c318818c2),(1,p 0x5c94a418c6),(2,p 0x4a52)] ?_
  decide +kernel

theorem step175442 : Forces 14 118 16 [1,3,0,10,8,0,6,11,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175443 : Forces 14 118 16 [1,3,15,10,8,0,6,11,13,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step181855 : Forces 14 118 17 [1,3,0,10,8,15,6,11,13,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181856 : Forces 14 118 17 [1,3,16,10,8,15,6,11,13,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step181857 : Forces 14 118 17 [1,3,0,10,8,15,6,11,13,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175444 : Forces 14 118 16 [1,3,0,10,8,15,6,11,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step181855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175445 : Forces 14 118 16 [1,3,0,10,8,0,6,11,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step164817 : Forces 14 118 15 [1,3,0,10,8,0,6,11,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175443⟩, True.intro⟩, True.intro⟩, step175444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139366 : Forces 14 118 14 [1,3,0,10,8,0,6,11,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164817
  decide +kernel

theorem step139367 : Forces 14 118 14 [1,3,0,10,8,0,6,11,0,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98372 : Forces 14 118 13 [1,3,0,10,8,0,6,11,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139364⟩, True.intro⟩, True.intro⟩, step139365⟩, True.intro⟩, True.intro⟩, step139366⟩, step139367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57379 : Forces 14 118 12 [1,3,0,10,8,0,6,11,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98372
  decide +kernel

theorem step139368 : Forces 14 118 14 [1,3,0,10,8,0,6,0,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139369 : Forces 14 118 14 [1,3,13,10,8,0,6,0,11,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139370 : Forces 14 118 14 [1,3,0,10,8,13,6,0,11,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step175446 : Forces 14 118 16 [1,3,0,10,8,0,6,13,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175447 : Forces 14 118 16 [1,3,15,10,8,0,6,13,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step181858 : Forces 14 118 17 [1,3,0,10,8,15,6,13,11,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181859 : Forces 14 118 17 [1,3,16,10,8,15,6,13,11,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step181860 : Forces 14 118 17 [1,3,0,10,8,15,6,13,11,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175448 : Forces 14 118 16 [1,3,0,10,8,15,6,13,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step181858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175449 : Forces 14 118 16 [1,3,0,10,8,0,6,13,11,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164818 : Forces 14 118 15 [1,3,0,10,8,0,6,13,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175447⟩, True.intro⟩, True.intro⟩, step175448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139371 : Forces 14 118 14 [1,3,0,10,8,0,6,13,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164818
  decide +kernel

theorem step139372 : Forces 14 118 14 [1,3,0,10,8,0,6,0,11,13,5,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step98373 : Forces 14 118 13 [1,3,0,10,8,0,6,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139369⟩, True.intro⟩, True.intro⟩, step139370⟩, True.intro⟩, step139371⟩, True.intro⟩, step139372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57380 : Forces 14 118 12 [1,3,0,10,8,0,6,0,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98373
  decide +kernel

theorem step57381 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,11,5,7,2] [] Required := by
  refine priced 10002 [(476,p 0xdae520e44831439882c518828c2),(953,p 0xba64a0e447314318824418820c2),(476,p 0x1344841c318c)] ?_
  decide +kernel

theorem step31107 : Forces 14 118 11 [1,3,0,10,8,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57377⟩, True.intro⟩, True.intro⟩, step57378⟩, True.intro⟩, step57379⟩, step57380⟩, step57381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31108 : Forces 14 118 11 [1,3,0,0,8,10,6,0,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba6890838b1c318818c2),(3334,p 0x154c84202108)] ?_
  decide +kernel

theorem step57382 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57383 : Forces 14 118 12 [1,3,11,0,8,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139373 : Forces 14 118 14 [1,3,0,11,8,0,6,10,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139374 : Forces 14 118 14 [1,3,13,11,8,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step139375 : Forces 14 118 14 [1,3,0,11,8,13,6,10,0,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step175450 : Forces 14 118 16 [1,3,0,11,8,0,6,10,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175451 : Forces 14 118 16 [1,3,15,11,8,0,6,10,13,0,5,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step175452 : Forces 14 118 16 [1,3,0,11,8,15,6,10,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step175453 : Forces 14 118 16 [1,3,0,11,8,0,6,10,13,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164819 : Forces 14 118 15 [1,3,0,11,8,0,6,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175451⟩, True.intro⟩, True.intro⟩, step175452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139376 : Forces 14 118 14 [1,3,0,11,8,0,6,10,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164819
  decide +kernel

theorem step139377 : Forces 14 118 14 [1,3,0,11,8,0,6,10,0,13,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step98374 : Forces 14 118 13 [1,3,0,11,8,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139374⟩, True.intro⟩, True.intro⟩, step139375⟩, True.intro⟩, True.intro⟩, step139376⟩, step139377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57384 : Forces 14 118 12 [1,3,0,11,8,0,6,10,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98374
  decide +kernel

theorem step57385 : Forces 14 118 12 [1,3,0,0,8,11,6,10,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step139378 : Forces 14 118 14 [1,3,0,0,8,0,6,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139379 : Forces 14 118 14 [1,3,13,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step139380 : Forces 14 118 14 [1,3,0,13,8,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139381 : Forces 14 118 14 [1,3,0,0,8,13,6,10,11,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139382 : Forces 14 118 14 [1,3,0,0,8,0,6,10,11,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98375 : Forces 14 118 13 [1,3,0,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139379⟩, step139380⟩, True.intro⟩, step139381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57386 : Forces 14 118 12 [1,3,0,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98375
  decide +kernel

theorem step57387 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,11,5,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step31109 : Forces 14 118 11 [1,3,0,0,8,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57383⟩, step57384⟩, True.intro⟩, step57385⟩, True.intro⟩, True.intro⟩, step57386⟩, step57387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57388 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57389 : Forces 14 118 12 [1,3,11,0,8,0,6,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139383 : Forces 14 118 14 [1,3,0,11,8,0,6,0,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139384 : Forces 14 118 14 [1,3,13,11,8,0,6,0,10,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139385 : Forces 14 118 14 [1,3,0,11,8,13,6,0,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step139386 : Forces 14 118 14 [1,3,0,11,8,0,6,13,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139387 : Forces 14 118 14 [1,3,0,11,8,0,6,0,10,13,5,7,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step98376 : Forces 14 118 13 [1,3,0,11,8,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139384⟩, True.intro⟩, True.intro⟩, step139385⟩, True.intro⟩, step139386⟩, True.intro⟩, step139387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57390 : Forces 14 118 12 [1,3,0,11,8,0,6,0,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98376
  decide +kernel

theorem step139388 : Forces 14 118 14 [1,3,0,0,8,11,6,0,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139389 : Forces 14 118 14 [1,3,13,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step175454 : Forces 14 118 16 [1,3,0,13,8,11,6,0,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175455 : Forces 14 118 16 [1,3,15,13,8,11,6,0,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step175456 : Forces 14 118 16 [1,3,0,13,8,11,6,15,10,0,5,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step175457 : Forces 14 118 16 [1,3,0,13,8,11,6,0,10,15,5,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step164820 : Forces 14 118 15 [1,3,0,13,8,11,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175456⟩, True.intro⟩, step175457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139390 : Forces 14 118 14 [1,3,0,13,8,11,6,0,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164820
  decide +kernel

theorem step139391 : Forces 14 118 14 [1,3,0,0,8,11,6,13,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step139392 : Forces 14 118 14 [1,3,0,0,8,11,6,0,10,13,5,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step98377 : Forces 14 118 13 [1,3,0,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139389⟩, step139390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139391⟩, True.intro⟩, step139392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57391 : Forces 14 118 12 [1,3,0,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98377
  decide +kernel

theorem step139393 : Forces 14 118 14 [1,3,0,0,8,0,6,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139394 : Forces 14 118 14 [1,3,13,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139395 : Forces 14 118 14 [1,3,0,13,8,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139396 : Forces 14 118 14 [1,3,0,0,8,13,6,11,10,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139397 : Forces 14 118 14 [1,3,0,0,8,0,6,11,10,13,5,7,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step98378 : Forces 14 118 13 [1,3,0,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139394⟩, step139395⟩, True.intro⟩, step139396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57392 : Forces 14 118 12 [1,3,0,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98378
  decide +kernel

theorem step57393 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31110 : Forces 14 118 11 [1,3,0,0,8,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57389⟩, step57390⟩, True.intro⟩, step57391⟩, True.intro⟩, step57392⟩, True.intro⟩, step57393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31111 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,10,5,7,2] [] Required := by
  refine priced 10000 [(476,p 0x1b5ca41c890628f2c518828c2),(1429,p 0x154c841c78e628b1c318818c2),(476,p 0x55121070c630b1c318818c2)] ?_
  decide +kernel

theorem step16976 : Forces 14 118 10 [1,3,0,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step31105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31106⟩, step31107⟩, True.intro⟩, step31108⟩, True.intro⟩, step31109⟩, step31110⟩, step31111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8255 : Forces 14 118 9 [1,3,0,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16976
  decide +kernel

theorem step8256 : Forces 14 118 9 [1,3,0,0,0,8,6,0,0,0,5,7,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step8257 : Forces 14 118 9 [1,3,0,0,0,0,6,8,0,0,5,7,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step31112 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step31113 : Forces 14 118 11 [1,3,10,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57394 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57395 : Forces 14 118 12 [1,3,11,10,0,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139398 : Forces 14 118 14 [1,3,0,10,11,0,6,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139399 : Forces 14 118 14 [1,3,13,10,11,0,6,0,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step175458 : Forces 14 118 16 [1,3,0,10,11,13,6,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175459 : Forces 14 118 16 [1,3,15,10,11,13,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175460 : Forces 14 118 16 [1,3,0,10,11,13,6,15,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step175461 : Forces 14 118 16 [1,3,0,10,11,13,6,0,8,15,5,7,2] [] Required := by
  refine priced 7 [(1,p 0x4c941c420c2c418820c2)] ?_
  decide +kernel

theorem step164821 : Forces 14 118 15 [1,3,0,10,11,13,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175460⟩, True.intro⟩, step175461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139400 : Forces 14 118 14 [1,3,0,10,11,13,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164821
  decide +kernel

theorem step139401 : Forces 14 118 14 [1,3,0,10,11,0,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139402 : Forces 14 118 14 [1,3,0,10,11,0,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step98379 : Forces 14 118 13 [1,3,0,10,11,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139399⟩, True.intro⟩, True.intro⟩, step139400⟩, True.intro⟩, step139401⟩, True.intro⟩, step139402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57396 : Forces 14 118 12 [1,3,0,10,11,0,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98379
  decide +kernel

theorem step57397 : Forces 14 118 12 [1,3,0,10,0,11,6,0,8,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139403 : Forces 14 118 14 [1,3,0,10,0,0,6,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139404 : Forces 14 118 14 [1,3,13,10,0,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175462 : Forces 14 118 16 [1,3,0,10,13,0,6,11,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175463 : Forces 14 118 16 [1,3,15,10,13,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181861 : Forces 14 118 17 [1,3,0,10,13,15,6,11,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181862 : Forces 14 118 17 [1,3,16,10,13,15,6,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181863 : Forces 14 118 17 [1,3,0,10,13,15,6,11,8,16,5,7,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step175464 : Forces 14 118 16 [1,3,0,10,13,15,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175465 : Forces 14 118 16 [1,3,0,10,13,0,6,11,8,15,5,7,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step164822 : Forces 14 118 15 [1,3,0,10,13,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175463⟩, True.intro⟩, True.intro⟩, step175464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139405 : Forces 14 118 14 [1,3,0,10,13,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164822
  decide +kernel

theorem step139406 : Forces 14 118 14 [1,3,0,10,0,13,6,11,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139407 : Forces 14 118 14 [1,3,0,10,0,0,6,11,8,13,5,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step98380 : Forces 14 118 13 [1,3,0,10,0,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139404⟩, True.intro⟩, step139405⟩, step139406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57398 : Forces 14 118 12 [1,3,0,10,0,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98380
  decide +kernel

theorem step57399 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31114 : Forces 14 118 11 [1,3,0,10,0,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57395⟩, True.intro⟩, step57396⟩, step57397⟩, True.intro⟩, step57398⟩, True.intro⟩, step57399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57400 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57401 : Forces 14 118 12 [1,3,11,0,10,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139408 : Forces 14 118 14 [1,3,0,11,10,0,6,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139409 : Forces 14 118 14 [1,3,13,11,10,0,6,0,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step175466 : Forces 14 118 16 [1,3,0,11,10,13,6,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175467 : Forces 14 118 16 [1,3,15,11,10,13,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175468 : Forces 14 118 16 [1,3,0,11,10,13,6,15,8,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step175469 : Forces 14 118 16 [1,3,0,11,10,13,6,0,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164823 : Forces 14 118 15 [1,3,0,11,10,13,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175468⟩, True.intro⟩, step175469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139410 : Forces 14 118 14 [1,3,0,11,10,13,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164823
  decide +kernel

theorem step139411 : Forces 14 118 14 [1,3,0,11,10,0,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step139412 : Forces 14 118 14 [1,3,0,11,10,0,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step98381 : Forces 14 118 13 [1,3,0,11,10,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139409⟩, True.intro⟩, True.intro⟩, step139410⟩, True.intro⟩, step139411⟩, True.intro⟩, step139412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57402 : Forces 14 118 12 [1,3,0,11,10,0,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98381
  decide +kernel

theorem step139413 : Forces 14 118 14 [1,3,0,0,10,11,6,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139414 : Forces 14 118 14 [1,3,13,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step175470 : Forces 14 118 16 [1,3,0,13,10,11,6,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181864 : Forces 14 118 17 [1,3,15,13,10,11,6,0,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181865 : Forces 14 118 17 [1,3,15,13,10,11,6,16,8,0,5,7,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step181866 : Forces 14 118 17 [1,3,15,13,10,11,6,0,8,16,5,7,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step175471 : Forces 14 118 16 [1,3,15,13,10,11,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181865⟩, True.intro⟩, step181866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175472 : Forces 14 118 16 [1,3,0,13,10,11,6,15,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step175473 : Forces 14 118 16 [1,3,0,13,10,11,6,0,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step164824 : Forces 14 118 15 [1,3,0,13,10,11,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175472⟩, True.intro⟩, step175473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139415 : Forces 14 118 14 [1,3,0,13,10,11,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164824
  decide +kernel

theorem step139416 : Forces 14 118 14 [1,3,0,0,10,11,6,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139417 : Forces 14 118 14 [1,3,0,0,10,11,6,0,8,13,5,7,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step98382 : Forces 14 118 13 [1,3,0,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139414⟩, step139415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139416⟩, True.intro⟩, step139417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57403 : Forces 14 118 12 [1,3,0,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98382
  decide +kernel

theorem step139418 : Forces 14 118 14 [1,3,0,0,10,0,6,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139419 : Forces 14 118 14 [1,3,13,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175474 : Forces 14 118 16 [1,3,0,13,10,0,6,11,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175475 : Forces 14 118 16 [1,3,15,13,10,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175476 : Forces 14 118 16 [1,3,0,13,10,15,6,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step175477 : Forces 14 118 16 [1,3,0,13,10,0,6,11,8,15,5,7,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step164825 : Forces 14 118 15 [1,3,0,13,10,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175475⟩, True.intro⟩, True.intro⟩, step175476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139420 : Forces 14 118 14 [1,3,0,13,10,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164825
  decide +kernel

theorem step139421 : Forces 14 118 14 [1,3,0,0,10,13,6,11,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139422 : Forces 14 118 14 [1,3,0,0,10,0,6,11,8,13,5,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step98383 : Forces 14 118 13 [1,3,0,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139419⟩, step139420⟩, True.intro⟩, step139421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57404 : Forces 14 118 12 [1,3,0,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98383
  decide +kernel

theorem step57405 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31115 : Forces 14 118 11 [1,3,0,0,10,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57401⟩, step57402⟩, True.intro⟩, step57403⟩, True.intro⟩, step57404⟩, True.intro⟩, step57405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57406 : Forces 14 118 12 [1,3,0,0,0,10,6,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step57407 : Forces 14 118 12 [1,3,11,0,0,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57408 : Forces 14 118 12 [1,3,0,11,0,10,6,0,8,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139423 : Forces 14 118 14 [1,3,0,0,11,10,6,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139424 : Forces 14 118 14 [1,3,13,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step175478 : Forces 14 118 16 [1,3,0,13,11,10,6,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175479 : Forces 14 118 16 [1,3,15,13,11,10,6,0,8,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step175480 : Forces 14 118 16 [1,3,0,13,11,10,6,15,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175481 : Forces 14 118 16 [1,3,0,13,11,10,6,0,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step164826 : Forces 14 118 15 [1,3,0,13,11,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175480⟩, True.intro⟩, step175481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139425 : Forces 14 118 14 [1,3,0,13,11,10,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164826
  decide +kernel

theorem step139426 : Forces 14 118 14 [1,3,0,0,11,10,6,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139427 : Forces 14 118 14 [1,3,0,0,11,10,6,0,8,13,5,7,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step98384 : Forces 14 118 13 [1,3,0,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139424⟩, step139425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139426⟩, True.intro⟩, step139427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57409 : Forces 14 118 12 [1,3,0,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98384
  decide +kernel

theorem step57410 : Forces 14 118 12 [1,3,0,0,0,10,6,11,8,0,5,7,2] [] Required := by
  refine priced 5002 [(278,p 0x6cd5245a9044f24418820c2),(1111,p 0x5a943491c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step57411 : Forces 14 118 12 [1,3,0,0,0,10,6,0,8,11,5,7,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step31116 : Forces 14 118 11 [1,3,0,0,0,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57407⟩, step57408⟩, step57409⟩, True.intro⟩, True.intro⟩, step57410⟩, True.intro⟩, step57411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31117 : Forces 14 118 11 [1,3,0,0,0,0,6,10,8,0,5,7,2] [] Required := by
  refine priced 10005 [(556,p 0x366a92314816a39344f2c518828c2),(1111,p 0x16a50f2cb1c318818c2),(555,p 0x14a50f2c91c318818c2),(1667,p 0x6962108)] ?_
  decide +kernel

theorem step31118 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step16977 : Forces 14 118 10 [1,3,0,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step31112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31113⟩, step31114⟩, step31115⟩, step31116⟩, True.intro⟩, step31117⟩, True.intro⟩, step31118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8258 : Forces 14 118 9 [1,3,0,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16977
  decide +kernel

theorem step8259 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,8,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step3443 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step8252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8253⟩, step8254⟩, step8255⟩, step8256⟩, True.intro⟩, step8257⟩, step8258⟩, step8259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3444 : Forces 14 118 8 [1,3,0,0,0,0,0,6,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5055344f34518828c2),(2,p 0x6cd62cdaa52504d13cd24418820c2),(2,p 0x6cd62caa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

end Pure14L118
