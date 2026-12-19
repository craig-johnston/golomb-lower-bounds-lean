import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32511 : Forces 13 101 9 [1,3,0,6,0,0,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step32512 : Forces 13 101 9 [1,3,8,6,0,0,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step69460 : Forces 13 101 10 [1,3,0,6,8,0,5,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step69461 : Forces 13 101 10 [1,3,9,6,8,0,5,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step69462 : Forces 13 101 10 [1,3,0,6,8,9,5,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69463 : Forces 13 101 10 [1,3,0,6,8,0,5,7,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step126576 : Forces 13 101 11 [1,3,0,6,8,0,5,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126577 : Forces 13 101 11 [1,3,10,6,8,0,5,7,0,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126578 : Forces 13 101 11 [1,3,0,6,8,10,5,7,0,9,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126579 : Forces 13 101 11 [1,3,0,6,8,0,5,7,10,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step126580 : Forces 13 101 11 [1,3,0,6,8,0,5,7,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69464 : Forces 13 101 10 [1,3,0,6,8,0,5,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step126576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126577⟩, True.intro⟩, True.intro⟩, step126578⟩, True.intro⟩, True.intro⟩, step126579⟩, True.intro⟩, step126580⟩, True.intro⟩
  decide +kernel

theorem step126581 : Forces 13 101 11 [1,3,0,6,8,0,5,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126582 : Forces 13 101 11 [1,3,10,6,8,0,5,7,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126583 : Forces 13 101 11 [1,3,0,6,8,10,5,7,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step126584 : Forces 13 101 11 [1,3,0,6,8,0,5,7,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step370170 : Forces 13 101 14 [1,3,0,6,8,0,5,7,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370171 : Forces 13 101 14 [1,3,13,6,8,0,5,7,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step370172 : Forces 13 101 14 [1,3,0,6,8,13,5,7,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370173 : Forces 13 101 14 [1,3,0,6,8,0,5,7,13,10,9,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step291054 : Forces 13 101 13 [1,3,0,6,8,0,5,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step370170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370171⟩, True.intro⟩, True.intro⟩, step370172⟩, True.intro⟩, True.intro⟩, step370173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200840 : Forces 13 101 12 [1,3,0,6,8,0,5,7,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step291054
  decide +kernel

theorem step126585 : Forces 13 101 11 [1,3,0,6,8,0,5,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200840
  decide +kernel

theorem step69465 : Forces 13 101 10 [1,3,0,6,8,0,5,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step126581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126582⟩, True.intro⟩, True.intro⟩, step126583⟩, True.intro⟩, True.intro⟩, step126584⟩, step126585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32513 : Forces 13 101 9 [1,3,0,6,8,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step69460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69461⟩, True.intro⟩, True.intro⟩, step69462⟩, True.intro⟩, True.intro⟩, step69463⟩, step69464⟩, step69465⟩, True.intro⟩
  decide +kernel

theorem step69466 : Forces 13 101 10 [1,3,0,6,0,8,5,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69467 : Forces 13 101 10 [1,3,9,6,0,8,5,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step69468 : Forces 13 101 10 [1,3,0,6,9,8,5,7,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69469 : Forces 13 101 10 [1,3,0,6,0,8,5,7,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step126586 : Forces 13 101 11 [1,3,0,6,0,8,5,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126587 : Forces 13 101 11 [1,3,10,6,0,8,5,7,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step126588 : Forces 13 101 11 [1,3,0,6,10,8,5,7,0,9,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126589 : Forces 13 101 11 [1,3,0,6,0,8,5,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126590 : Forces 13 101 11 [1,3,0,6,0,8,5,7,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69470 : Forces 13 101 10 [1,3,0,6,0,8,5,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step126586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126587⟩, True.intro⟩, step126588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126589⟩, True.intro⟩, step126590⟩, True.intro⟩
  decide +kernel

theorem step126591 : Forces 13 101 11 [1,3,0,6,0,8,5,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step126592 : Forces 13 101 11 [1,3,10,6,0,8,5,7,0,0,9,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step126593 : Forces 13 101 11 [1,3,0,6,10,8,5,7,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step414662 : Forces 13 101 15 [1,3,0,6,0,8,5,7,10,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414663 : Forces 13 101 15 [1,3,14,6,0,8,5,7,10,0,9,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step414664 : Forces 13 101 15 [1,3,0,6,14,8,5,7,10,0,9,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step436605 : Forces 13 101 16 [1,3,0,6,0,8,5,7,10,14,9,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436606 : Forces 13 101 16 [1,3,15,6,0,8,5,7,10,14,9,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step436607 : Forces 13 101 16 [1,3,0,6,15,8,5,7,10,14,9,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step414665 : Forces 13 101 15 [1,3,0,6,0,8,5,7,10,14,9,2] [] Required := by
  refine splitGap ?_ step436605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436606⟩, True.intro⟩, step436607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370174 : Forces 13 101 14 [1,3,0,6,0,8,5,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step414662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414663⟩, True.intro⟩, step414664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291055 : Forces 13 101 13 [1,3,0,6,0,8,5,7,10,0,9,2] [] Required := by
  refine advance 5 7 ?_ step370174
  decide +kernel

theorem step200841 : Forces 13 101 12 [1,3,0,6,0,8,5,7,10,0,9,2] [] Required := by
  refine advance 6 8 ?_ step291055
  decide +kernel

theorem step126594 : Forces 13 101 11 [1,3,0,6,0,8,5,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200841
  decide +kernel

theorem step414666 : Forces 13 101 15 [1,3,0,6,0,8,5,7,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414667 : Forces 13 101 15 [1,3,14,6,0,8,5,7,0,10,9,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step414668 : Forces 13 101 15 [1,3,0,6,14,8,5,7,0,10,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step414669 : Forces 13 101 15 [1,3,0,6,0,8,5,7,14,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step370175 : Forces 13 101 14 [1,3,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step414666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414667⟩, True.intro⟩, step414668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291056 : Forces 13 101 13 [1,3,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step370175
  decide +kernel

theorem step200842 : Forces 13 101 12 [1,3,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step291056
  decide +kernel

theorem step126595 : Forces 13 101 11 [1,3,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200842
  decide +kernel

theorem step69471 : Forces 13 101 10 [1,3,0,6,0,8,5,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step126591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126592⟩, True.intro⟩, step126593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126594⟩, step126595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32514 : Forces 13 101 9 [1,3,0,6,0,8,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step69466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69467⟩, True.intro⟩, step69468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69469⟩, step69470⟩, step69471⟩, True.intro⟩
  decide +kernel

theorem step69472 : Forces 13 101 10 [1,3,0,6,0,0,5,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step69473 : Forces 13 101 10 [1,3,9,6,0,0,5,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step69474 : Forces 13 101 10 [1,3,0,6,9,0,5,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69475 : Forces 13 101 10 [1,3,0,6,0,9,5,7,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69476 : Forces 13 101 10 [1,3,0,6,0,0,5,7,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126596 : Forces 13 101 11 [1,3,0,6,0,0,5,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step126597 : Forces 13 101 11 [1,3,10,6,0,0,5,7,8,0,9,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step126598 : Forces 13 101 11 [1,3,0,6,10,0,5,7,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step126599 : Forces 13 101 11 [1,3,0,6,0,10,5,7,8,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step126600 : Forces 13 101 11 [1,3,0,6,0,0,5,7,8,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step69477 : Forces 13 101 10 [1,3,0,6,0,0,5,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step126596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126597⟩, True.intro⟩, step126598⟩, step126599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32515 : Forces 13 101 9 [1,3,0,6,0,0,5,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step69472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69473⟩, True.intro⟩, step69474⟩, step69475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69476⟩, step69477⟩, True.intro⟩
  decide +kernel

theorem step69478 : Forces 13 101 10 [1,3,0,6,0,0,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69479 : Forces 13 101 10 [1,3,9,6,0,0,5,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step126601 : Forces 13 101 11 [1,3,0,6,9,0,5,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126602 : Forces 13 101 11 [1,3,10,6,9,0,5,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step126603 : Forces 13 101 11 [1,3,0,6,9,10,5,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126604 : Forces 13 101 11 [1,3,0,6,9,0,5,7,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step126605 : Forces 13 101 11 [1,3,0,6,9,0,5,7,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69480 : Forces 13 101 10 [1,3,0,6,9,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step126601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126602⟩, True.intro⟩, True.intro⟩, step126603⟩, True.intro⟩, True.intro⟩, step126604⟩, True.intro⟩, step126605⟩, True.intro⟩
  decide +kernel

theorem step126606 : Forces 13 101 11 [1,3,0,6,0,9,5,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126607 : Forces 13 101 11 [1,3,10,6,0,9,5,7,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step126608 : Forces 13 101 11 [1,3,0,6,10,9,5,7,0,8,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step126609 : Forces 13 101 11 [1,3,0,6,0,9,5,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126610 : Forces 13 101 11 [1,3,0,6,0,9,5,7,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69481 : Forces 13 101 10 [1,3,0,6,0,9,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step126606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126607⟩, True.intro⟩, step126608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126609⟩, True.intro⟩, step126610⟩, True.intro⟩
  decide +kernel

theorem step69482 : Forces 13 101 10 [1,3,0,6,0,0,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126611 : Forces 13 101 11 [1,3,0,6,0,0,5,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step126612 : Forces 13 101 11 [1,3,10,6,0,0,5,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step370176 : Forces 13 101 14 [1,3,0,6,10,0,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370177 : Forces 13 101 14 [1,3,13,6,10,0,5,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step414670 : Forces 13 101 15 [1,3,0,6,10,13,5,7,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414671 : Forces 13 101 15 [1,3,14,6,10,13,5,7,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414672 : Forces 13 101 15 [1,3,0,6,10,13,5,7,14,8,9,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step370178 : Forces 13 101 14 [1,3,0,6,10,13,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step414670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370179 : Forces 13 101 14 [1,3,0,6,10,0,5,7,13,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step291057 : Forces 13 101 13 [1,3,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step370176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370177⟩, True.intro⟩, True.intro⟩, step370178⟩, True.intro⟩, True.intro⟩, step370179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200843 : Forces 13 101 12 [1,3,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step291057
  decide +kernel

theorem step126613 : Forces 13 101 11 [1,3,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200843
  decide +kernel

theorem step370180 : Forces 13 101 14 [1,3,0,6,0,10,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370181 : Forces 13 101 14 [1,3,13,6,0,10,5,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370182 : Forces 13 101 14 [1,3,0,6,13,10,5,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step370183 : Forces 13 101 14 [1,3,0,6,0,10,5,7,13,8,9,2] [] Required := by
  refine priced 10000 [(513,p 0x2241482c518828c2),(833,p 0x1e314824418820c2),(64,p 0x16294824418820c2),(32,p 0x162948)] ?_
  decide +kernel

theorem step291058 : Forces 13 101 13 [1,3,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step370180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370181⟩, True.intro⟩, step370182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200844 : Forces 13 101 12 [1,3,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step291058
  decide +kernel

theorem step126614 : Forces 13 101 11 [1,3,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200844
  decide +kernel

theorem step126615 : Forces 13 101 11 [1,3,0,6,0,0,5,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step69483 : Forces 13 101 10 [1,3,0,6,0,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step126611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126612⟩, True.intro⟩, step126613⟩, step126614⟩, True.intro⟩, True.intro⟩, step126615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32516 : Forces 13 101 9 [1,3,0,6,0,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step69478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69479⟩, True.intro⟩, step69480⟩, step69481⟩, True.intro⟩, True.intro⟩, step69482⟩, True.intro⟩, step69483⟩, True.intro⟩
  decide +kernel

theorem step69484 : Forces 13 101 10 [1,3,0,6,0,0,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69485 : Forces 13 101 10 [1,3,9,6,0,0,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step200845 : Forces 13 101 12 [1,3,0,6,9,0,5,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200846 : Forces 13 101 12 [1,3,11,6,9,0,5,7,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step370184 : Forces 13 101 14 [1,3,0,6,9,11,5,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370185 : Forces 13 101 14 [1,3,13,6,9,11,5,7,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step370186 : Forces 13 101 14 [1,3,0,6,9,11,5,7,13,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step370187 : Forces 13 101 14 [1,3,0,6,9,11,5,7,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291059 : Forces 13 101 13 [1,3,0,6,9,11,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step370184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370186⟩, step370187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200847 : Forces 13 101 12 [1,3,0,6,9,11,5,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291059
  decide +kernel

theorem step370188 : Forces 13 101 14 [1,3,0,6,9,0,5,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370189 : Forces 13 101 14 [1,3,13,6,9,0,5,7,11,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step370190 : Forces 13 101 14 [1,3,0,6,9,13,5,7,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step370191 : Forces 13 101 14 [1,3,0,6,9,0,5,7,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291060 : Forces 13 101 13 [1,3,0,6,9,0,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step370188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370189⟩, True.intro⟩, True.intro⟩, step370190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200848 : Forces 13 101 12 [1,3,0,6,9,0,5,7,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291060
  decide +kernel

theorem step370192 : Forces 13 101 14 [1,3,0,6,9,0,5,7,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370193 : Forces 13 101 14 [1,3,13,6,9,0,5,7,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step414673 : Forces 13 101 15 [1,3,0,6,9,13,5,7,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414674 : Forces 13 101 15 [1,3,14,6,9,13,5,7,0,11,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step414675 : Forces 13 101 15 [1,3,0,6,9,13,5,7,14,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step370194 : Forces 13 101 14 [1,3,0,6,9,13,5,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step414673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414676 : Forces 13 101 15 [1,3,0,6,9,0,5,7,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414677 : Forces 13 101 15 [1,3,14,6,9,0,5,7,13,11,8,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step414678 : Forces 13 101 15 [1,3,0,6,9,14,5,7,13,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step370195 : Forces 13 101 14 [1,3,0,6,9,0,5,7,13,11,8,2] [] Required := by
  refine splitGap ?_ step414676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414677⟩, True.intro⟩, True.intro⟩, step414678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291061 : Forces 13 101 13 [1,3,0,6,9,0,5,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step370192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370193⟩, True.intro⟩, True.intro⟩, step370194⟩, True.intro⟩, True.intro⟩, step370195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200849 : Forces 13 101 12 [1,3,0,6,9,0,5,7,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step291061
  decide +kernel

theorem step126616 : Forces 13 101 11 [1,3,0,6,9,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step200845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200846⟩, True.intro⟩, True.intro⟩, step200847⟩, True.intro⟩, True.intro⟩, step200848⟩, step200849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69486 : Forces 13 101 10 [1,3,0,6,9,0,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126616
  decide +kernel

theorem step200850 : Forces 13 101 12 [1,3,0,6,0,9,5,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200851 : Forces 13 101 12 [1,3,11,6,0,9,5,7,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step370196 : Forces 13 101 14 [1,3,0,6,11,9,5,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370197 : Forces 13 101 14 [1,3,13,6,11,9,5,7,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step370198 : Forces 13 101 14 [1,3,0,6,11,9,5,7,13,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step370199 : Forces 13 101 14 [1,3,0,6,11,9,5,7,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step291062 : Forces 13 101 13 [1,3,0,6,11,9,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step370196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370198⟩, step370199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200852 : Forces 13 101 12 [1,3,0,6,11,9,5,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291062
  decide +kernel

theorem step370200 : Forces 13 101 14 [1,3,0,6,0,9,5,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370201 : Forces 13 101 14 [1,3,13,6,0,9,5,7,11,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step436608 : Forces 13 101 16 [1,3,0,6,13,9,5,7,11,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436609 : Forces 13 101 16 [1,3,15,6,13,9,5,7,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step436610 : Forces 13 101 16 [1,3,0,6,13,9,5,7,11,15,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step414679 : Forces 13 101 15 [1,3,0,6,13,9,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step436608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370202 : Forces 13 101 14 [1,3,0,6,13,9,5,7,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step414679
  decide +kernel

theorem step370203 : Forces 13 101 14 [1,3,0,6,0,9,5,7,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291063 : Forces 13 101 13 [1,3,0,6,0,9,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step370200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370201⟩, True.intro⟩, step370202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200853 : Forces 13 101 12 [1,3,0,6,0,9,5,7,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291063
  decide +kernel

theorem step200854 : Forces 13 101 12 [1,3,0,6,0,9,5,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step126617 : Forces 13 101 11 [1,3,0,6,0,9,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step200850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200851⟩, True.intro⟩, step200852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200853⟩, step200854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69487 : Forces 13 101 10 [1,3,0,6,0,9,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126617
  decide +kernel

theorem step200855 : Forces 13 101 12 [1,3,0,6,0,0,5,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step200856 : Forces 13 101 12 [1,3,11,6,0,0,5,7,9,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step370204 : Forces 13 101 14 [1,3,0,6,11,0,5,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370205 : Forces 13 101 14 [1,3,13,6,11,0,5,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step414680 : Forces 13 101 15 [1,3,0,6,11,13,5,7,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414681 : Forces 13 101 15 [1,3,14,6,11,13,5,7,9,0,8,2] [] Required := by
  refine collision 1 5 5 9 34 ?_
  decide +kernel

theorem step414682 : Forces 13 101 15 [1,3,0,6,11,13,5,7,9,14,8,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step370206 : Forces 13 101 14 [1,3,0,6,11,13,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step414680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370207 : Forces 13 101 14 [1,3,0,6,11,0,5,7,9,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step291064 : Forces 13 101 13 [1,3,0,6,11,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step370204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370205⟩, True.intro⟩, True.intro⟩, step370206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200857 : Forces 13 101 12 [1,3,0,6,11,0,5,7,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291064
  decide +kernel

theorem step200858 : Forces 13 101 12 [1,3,0,6,0,11,5,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step200859 : Forces 13 101 12 [1,3,0,6,0,0,5,7,9,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step126618 : Forces 13 101 11 [1,3,0,6,0,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step200855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200856⟩, True.intro⟩, step200857⟩, step200858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69488 : Forces 13 101 10 [1,3,0,6,0,0,5,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126618
  decide +kernel

theorem step200860 : Forces 13 101 12 [1,3,0,6,0,0,5,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step200861 : Forces 13 101 12 [1,3,11,6,0,0,5,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200862 : Forces 13 101 12 [1,3,0,6,11,0,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step370208 : Forces 13 101 14 [1,3,0,6,0,11,5,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370209 : Forces 13 101 14 [1,3,13,6,0,11,5,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370210 : Forces 13 101 14 [1,3,0,6,13,11,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414683 : Forces 13 101 15 [1,3,0,6,0,11,5,7,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414684 : Forces 13 101 15 [1,3,14,6,0,11,5,7,13,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414685 : Forces 13 101 15 [1,3,0,6,14,11,5,7,13,9,8,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step370211 : Forces 13 101 14 [1,3,0,6,0,11,5,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step414683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414684⟩, True.intro⟩, step414685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291065 : Forces 13 101 13 [1,3,0,6,0,11,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step370208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370209⟩, True.intro⟩, step370210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200863 : Forces 13 101 12 [1,3,0,6,0,11,5,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step291065
  decide +kernel

theorem step200864 : Forces 13 101 12 [1,3,0,6,0,0,5,7,11,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step126619 : Forces 13 101 11 [1,3,0,6,0,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step200860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200861⟩, True.intro⟩, step200862⟩, step200863⟩, True.intro⟩, True.intro⟩, step200864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69489 : Forces 13 101 10 [1,3,0,6,0,0,5,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126619
  decide +kernel

theorem step32517 : Forces 13 101 9 [1,3,0,6,0,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step69484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69485⟩, True.intro⟩, step69486⟩, step69487⟩, True.intro⟩, True.intro⟩, step69488⟩, step69489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14519 : Forces 13 101 8 [1,3,0,6,0,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32512⟩, True.intro⟩, step32513⟩, step32514⟩, True.intro⟩, True.intro⟩, step32515⟩, step32516⟩, step32517⟩, True.intro⟩
  decide +kernel

end Pure13L101
