import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75211 : Forces 13 101 10 [1,7,0,3,0,0,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step75212 : Forces 13 101 10 [1,7,9,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step135078 : Forces 13 101 11 [1,7,0,3,9,0,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135079 : Forces 13 101 11 [1,7,10,3,9,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step211440 : Forces 13 101 12 [1,7,0,3,9,10,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step211441 : Forces 13 101 12 [1,7,11,3,9,10,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step377348 : Forces 13 101 14 [1,7,0,3,9,10,5,11,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377349 : Forces 13 101 14 [1,7,13,3,9,10,5,11,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377350 : Forces 13 101 14 [1,7,0,3,9,10,5,11,13,0,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step377351 : Forces 13 101 14 [1,7,0,3,9,10,5,11,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step303997 : Forces 13 101 13 [1,7,0,3,9,10,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step377348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377350⟩, step377351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211442 : Forces 13 101 12 [1,7,0,3,9,10,5,11,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step303997
  decide +kernel

theorem step377352 : Forces 13 101 14 [1,7,0,3,9,10,5,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377353 : Forces 13 101 14 [1,7,13,3,9,10,5,0,11,0,4,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step377354 : Forces 13 101 14 [1,7,0,3,9,10,5,13,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step377355 : Forces 13 101 14 [1,7,0,3,9,10,5,0,11,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step303998 : Forces 13 101 13 [1,7,0,3,9,10,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step377352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377354⟩, True.intro⟩, step377355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211443 : Forces 13 101 12 [1,7,0,3,9,10,5,0,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step303998
  decide +kernel

theorem step211444 : Forces 13 101 12 [1,7,0,3,9,10,5,0,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135080 : Forces 13 101 11 [1,7,0,3,9,10,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step211440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211442⟩, step211443⟩, step211444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211445 : Forces 13 101 12 [1,7,0,3,9,0,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211446 : Forces 13 101 12 [1,7,11,3,9,0,5,10,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step377356 : Forces 13 101 14 [1,7,0,3,9,11,5,10,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377357 : Forces 13 101 14 [1,7,13,3,9,11,5,10,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377358 : Forces 13 101 14 [1,7,0,3,9,11,5,10,13,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step418399 : Forces 13 101 15 [1,7,0,3,9,11,5,10,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418400 : Forces 13 101 15 [1,7,14,3,9,11,5,10,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step450674 : Forces 13 101 19 [1,7,0,3,9,11,5,10,14,13,4,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450675 : Forces 13 101 19 [1,7,18,3,9,11,5,10,14,13,4,2] [] Required := by
  refine collision 2 6 7 11 41 ?_
  decide +kernel

theorem step449916 : Forces 13 101 18 [1,7,0,3,9,11,5,10,14,13,4,2] [] Required := by
  refine splitGap ?_ step450674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446679 : Forces 13 101 17 [1,7,0,3,9,11,5,10,14,13,4,2] [] Required := by
  refine advance 9 11 ?_ step449916
  decide +kernel

theorem step438583 : Forces 13 101 16 [1,7,0,3,9,11,5,10,14,13,4,2] [] Required := by
  refine advance 5 7 ?_ step446679
  decide +kernel

theorem step418401 : Forces 13 101 15 [1,7,0,3,9,11,5,10,14,13,4,2] [] Required := by
  refine advance 6 8 ?_ step438583
  decide +kernel

theorem step377359 : Forces 13 101 14 [1,7,0,3,9,11,5,10,0,13,4,2] [] Required := by
  refine splitGap ?_ step418399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303999 : Forces 13 101 13 [1,7,0,3,9,11,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step377356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377358⟩, step377359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211447 : Forces 13 101 12 [1,7,0,3,9,11,5,10,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step303999
  decide +kernel

theorem step377360 : Forces 13 101 14 [1,7,0,3,9,0,5,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377361 : Forces 13 101 14 [1,7,13,3,9,0,5,10,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step418402 : Forces 13 101 15 [1,7,0,3,9,13,5,10,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418403 : Forces 13 101 15 [1,7,14,3,9,13,5,10,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step418404 : Forces 13 101 15 [1,7,0,3,9,13,5,10,11,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step377362 : Forces 13 101 14 [1,7,0,3,9,13,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step418402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418405 : Forces 13 101 15 [1,7,0,3,9,0,5,10,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418406 : Forces 13 101 15 [1,7,14,3,9,0,5,10,11,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418407 : Forces 13 101 15 [1,7,0,3,9,14,5,10,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377363 : Forces 13 101 14 [1,7,0,3,9,0,5,10,11,13,4,2] [] Required := by
  refine splitGap ?_ step418405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418406⟩, True.intro⟩, True.intro⟩, step418407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304000 : Forces 13 101 13 [1,7,0,3,9,0,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step377360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377361⟩, True.intro⟩, True.intro⟩, step377362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211448 : Forces 13 101 12 [1,7,0,3,9,0,5,10,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304000
  decide +kernel

theorem step211449 : Forces 13 101 12 [1,7,0,3,9,0,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135081 : Forces 13 101 11 [1,7,0,3,9,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step211445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211446⟩, True.intro⟩, True.intro⟩, step211447⟩, True.intro⟩, True.intro⟩, step211448⟩, step211449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211450 : Forces 13 101 12 [1,7,0,3,9,0,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211451 : Forces 13 101 12 [1,7,11,3,9,0,5,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step377364 : Forces 13 101 14 [1,7,0,3,9,11,5,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377365 : Forces 13 101 14 [1,7,13,3,9,11,5,0,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377366 : Forces 13 101 14 [1,7,0,3,9,11,5,13,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step377367 : Forces 13 101 14 [1,7,0,3,9,11,5,0,10,13,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step304001 : Forces 13 101 13 [1,7,0,3,9,11,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step377364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377366⟩, True.intro⟩, step377367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211452 : Forces 13 101 12 [1,7,0,3,9,11,5,0,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304001
  decide +kernel

theorem step377368 : Forces 13 101 14 [1,7,0,3,9,0,5,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377369 : Forces 13 101 14 [1,7,13,3,9,0,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step418408 : Forces 13 101 15 [1,7,0,3,9,13,5,11,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418409 : Forces 13 101 15 [1,7,14,3,9,13,5,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step418410 : Forces 13 101 15 [1,7,0,3,9,13,5,11,10,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step377370 : Forces 13 101 14 [1,7,0,3,9,13,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step418408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418411 : Forces 13 101 15 [1,7,0,3,9,0,5,11,10,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418412 : Forces 13 101 15 [1,7,14,3,9,0,5,11,10,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418413 : Forces 13 101 15 [1,7,0,3,9,14,5,11,10,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377371 : Forces 13 101 14 [1,7,0,3,9,0,5,11,10,13,4,2] [] Required := by
  refine splitGap ?_ step418411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418412⟩, True.intro⟩, True.intro⟩, step418413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304002 : Forces 13 101 13 [1,7,0,3,9,0,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step377368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377369⟩, True.intro⟩, True.intro⟩, step377370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211453 : Forces 13 101 12 [1,7,0,3,9,0,5,11,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304002
  decide +kernel

theorem step377372 : Forces 13 101 14 [1,7,0,3,9,0,5,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377373 : Forces 13 101 14 [1,7,13,3,9,0,5,0,10,11,4,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step377374 : Forces 13 101 14 [1,7,0,3,9,13,5,0,10,11,4,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step418414 : Forces 13 101 15 [1,7,0,3,9,0,5,13,10,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418415 : Forces 13 101 15 [1,7,14,3,9,0,5,13,10,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418416 : Forces 13 101 15 [1,7,0,3,9,14,5,13,10,11,4,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step377375 : Forces 13 101 14 [1,7,0,3,9,0,5,13,10,11,4,2] [] Required := by
  refine splitGap ?_ step418414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418415⟩, True.intro⟩, True.intro⟩, step418416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304003 : Forces 13 101 13 [1,7,0,3,9,0,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step377372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377373⟩, True.intro⟩, True.intro⟩, step377374⟩, True.intro⟩, step377375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211454 : Forces 13 101 12 [1,7,0,3,9,0,5,0,10,11,4,2] [] Required := by
  refine advance 3 5 ?_ step304003
  decide +kernel

theorem step135082 : Forces 13 101 11 [1,7,0,3,9,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211451⟩, True.intro⟩, True.intro⟩, step211452⟩, True.intro⟩, step211453⟩, True.intro⟩, step211454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211455 : Forces 13 101 12 [1,7,0,3,9,0,5,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211456 : Forces 13 101 12 [1,7,11,3,9,0,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211457 : Forces 13 101 12 [1,7,0,3,9,11,5,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step211458 : Forces 13 101 12 [1,7,0,3,9,0,5,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step377376 : Forces 13 101 14 [1,7,0,3,9,0,5,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377377 : Forces 13 101 14 [1,7,13,3,9,0,5,0,11,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377378 : Forces 13 101 14 [1,7,0,3,9,13,5,0,11,10,4,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step438584 : Forces 13 101 16 [1,7,0,3,9,0,5,13,11,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438585 : Forces 13 101 16 [1,7,15,3,9,0,5,13,11,10,4,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step438586 : Forces 13 101 16 [1,7,0,3,9,15,5,13,11,10,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step418417 : Forces 13 101 15 [1,7,0,3,9,0,5,13,11,10,4,2] [] Required := by
  refine splitGap ?_ step438584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438585⟩, True.intro⟩, True.intro⟩, step438586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377379 : Forces 13 101 14 [1,7,0,3,9,0,5,13,11,10,4,2] [] Required := by
  refine advance 9 11 ?_ step418417
  decide +kernel

theorem step304004 : Forces 13 101 13 [1,7,0,3,9,0,5,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step377376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377377⟩, True.intro⟩, True.intro⟩, step377378⟩, True.intro⟩, step377379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211459 : Forces 13 101 12 [1,7,0,3,9,0,5,0,11,10,4,2] [] Required := by
  refine advance 3 5 ?_ step304004
  decide +kernel

theorem step135083 : Forces 13 101 11 [1,7,0,3,9,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step211455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211456⟩, True.intro⟩, True.intro⟩, step211457⟩, True.intro⟩, step211458⟩, step211459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75213 : Forces 13 101 10 [1,7,0,3,9,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step135078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135079⟩, True.intro⟩, True.intro⟩, step135080⟩, True.intro⟩, step135081⟩, step135082⟩, step135083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135084 : Forces 13 101 11 [1,7,0,3,0,9,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step135085 : Forces 13 101 11 [1,7,10,3,0,9,5,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6574c941c420c3c62902946),(1,p 0x194d32107162948)] ?_
  decide +kernel

theorem step211460 : Forces 13 101 12 [1,7,0,3,10,9,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step211461 : Forces 13 101 12 [1,7,11,3,10,9,5,0,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step304005 : Forces 13 101 13 [1,7,0,3,10,9,5,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step304006 : Forces 13 101 13 [1,7,12,3,10,9,5,11,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step438587 : Forces 13 101 16 [1,7,0,3,10,9,5,11,12,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438588 : Forces 13 101 16 [1,7,15,3,10,9,5,11,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step438589 : Forces 13 101 16 [1,7,0,3,10,9,5,11,12,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step418418 : Forces 13 101 15 [1,7,0,3,10,9,5,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step438587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377380 : Forces 13 101 14 [1,7,0,3,10,9,5,11,12,0,4,2] [] Required := by
  refine advance 5 7 ?_ step418418
  decide +kernel

theorem step304007 : Forces 13 101 13 [1,7,0,3,10,9,5,11,12,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377380
  decide +kernel

theorem step304008 : Forces 13 101 13 [1,7,0,3,10,9,5,11,0,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211462 : Forces 13 101 12 [1,7,0,3,10,9,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step304005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304007⟩, step304008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304009 : Forces 13 101 13 [1,7,0,3,10,9,5,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304010 : Forces 13 101 13 [1,7,12,3,10,9,5,0,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step438590 : Forces 13 101 16 [1,7,0,3,10,9,5,12,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438591 : Forces 13 101 16 [1,7,15,3,10,9,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step438592 : Forces 13 101 16 [1,7,0,3,10,9,5,12,11,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step418419 : Forces 13 101 15 [1,7,0,3,10,9,5,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step438590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377381 : Forces 13 101 14 [1,7,0,3,10,9,5,12,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step418419
  decide +kernel

theorem step304011 : Forces 13 101 13 [1,7,0,3,10,9,5,12,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377381
  decide +kernel

theorem step304012 : Forces 13 101 13 [1,7,0,3,10,9,5,0,11,12,4,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step211463 : Forces 13 101 12 [1,7,0,3,10,9,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step304009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304011⟩, True.intro⟩, step304012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304013 : Forces 13 101 13 [1,7,0,3,10,9,5,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step304014 : Forces 13 101 13 [1,7,12,3,10,9,5,0,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304015 : Forces 13 101 13 [1,7,0,3,10,9,5,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step304016 : Forces 13 101 13 [1,7,0,3,10,9,5,0,12,11,4,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step211464 : Forces 13 101 12 [1,7,0,3,10,9,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step304013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304015⟩, step304016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135086 : Forces 13 101 11 [1,7,0,3,10,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step211460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211462⟩, step211463⟩, step211464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211465 : Forces 13 101 12 [1,7,0,3,0,9,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211466 : Forces 13 101 12 [1,7,11,3,0,9,5,10,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step211467 : Forces 13 101 12 [1,7,0,3,11,9,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step304017 : Forces 13 101 13 [1,7,0,3,0,9,5,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304018 : Forces 13 101 13 [1,7,12,3,0,9,5,10,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304019 : Forces 13 101 13 [1,7,0,3,12,9,5,10,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step377382 : Forces 13 101 14 [1,7,0,3,0,9,5,10,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377383 : Forces 13 101 14 [1,7,13,3,0,9,5,10,11,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377384 : Forces 13 101 14 [1,7,0,3,13,9,5,10,11,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step304020 : Forces 13 101 13 [1,7,0,3,0,9,5,10,11,12,4,2] [] Required := by
  refine splitGap ?_ step377382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377383⟩, True.intro⟩, step377384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211468 : Forces 13 101 12 [1,7,0,3,0,9,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step304017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304018⟩, True.intro⟩, step304019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211469 : Forces 13 101 12 [1,7,0,3,0,9,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135087 : Forces 13 101 11 [1,7,0,3,0,9,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step211465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211466⟩, True.intro⟩, step211467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211468⟩, step211469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211470 : Forces 13 101 12 [1,7,0,3,0,9,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211471 : Forces 13 101 12 [1,7,11,3,0,9,5,0,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step211472 : Forces 13 101 12 [1,7,0,3,11,9,5,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step304021 : Forces 13 101 13 [1,7,0,3,0,9,5,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377385 : Forces 13 101 14 [1,7,12,3,0,9,5,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step377386 : Forces 13 101 14 [1,7,12,3,13,9,5,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377387 : Forces 13 101 14 [1,7,12,3,0,9,5,11,10,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step304022 : Forces 13 101 13 [1,7,12,3,0,9,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step377385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304023 : Forces 13 101 13 [1,7,0,3,12,9,5,11,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step304024 : Forces 13 101 13 [1,7,0,3,0,9,5,11,10,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211473 : Forces 13 101 12 [1,7,0,3,0,9,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step304021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304022⟩, True.intro⟩, step304023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304025 : Forces 13 101 13 [1,7,0,3,0,9,5,0,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step304026 : Forces 13 101 13 [1,7,12,3,0,9,5,0,10,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304027 : Forces 13 101 13 [1,7,0,3,12,9,5,0,10,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304028 : Forces 13 101 13 [1,7,0,3,0,9,5,12,10,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step211474 : Forces 13 101 12 [1,7,0,3,0,9,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step304025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304026⟩, True.intro⟩, step304027⟩, True.intro⟩, True.intro⟩, step304028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135088 : Forces 13 101 11 [1,7,0,3,0,9,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211471⟩, True.intro⟩, step211472⟩, True.intro⟩, True.intro⟩, step211473⟩, True.intro⟩, step211474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135089 : Forces 13 101 11 [1,7,0,3,0,9,5,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75214 : Forces 13 101 10 [1,7,0,3,0,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step135084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135085⟩, True.intro⟩, step135086⟩, True.intro⟩, True.intro⟩, step135087⟩, step135088⟩, step135089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135090 : Forces 13 101 11 [1,7,0,3,0,0,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step135091 : Forces 13 101 11 [1,7,10,3,0,0,5,9,0,0,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x65525281293913452902946),(1428,p 0x653252812938f2c52902946)] ?_
  decide +kernel

theorem step211475 : Forces 13 101 12 [1,7,0,3,10,0,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211476 : Forces 13 101 12 [1,7,11,3,10,0,5,9,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step304029 : Forces 13 101 13 [1,7,0,3,10,11,5,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step304030 : Forces 13 101 13 [1,7,12,3,10,11,5,9,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step304031 : Forces 13 101 13 [1,7,0,3,10,11,5,9,12,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step304032 : Forces 13 101 13 [1,7,0,3,10,11,5,9,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211477 : Forces 13 101 12 [1,7,0,3,10,11,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step304029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304031⟩, step304032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304033 : Forces 13 101 13 [1,7,0,3,10,0,5,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304034 : Forces 13 101 13 [1,7,12,3,10,0,5,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step304035 : Forces 13 101 13 [1,7,0,3,10,12,5,9,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304036 : Forces 13 101 13 [1,7,0,3,10,0,5,9,11,12,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step211478 : Forces 13 101 12 [1,7,0,3,10,0,5,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step304033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304034⟩, True.intro⟩, True.intro⟩, step304035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304037 : Forces 13 101 13 [1,7,0,3,10,0,5,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304038 : Forces 13 101 13 [1,7,12,3,10,0,5,9,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304039 : Forces 13 101 13 [1,7,0,3,10,12,5,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304040 : Forces 13 101 13 [1,7,0,3,10,0,5,9,12,11,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step211479 : Forces 13 101 12 [1,7,0,3,10,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step304037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304038⟩, True.intro⟩, True.intro⟩, step304039⟩, True.intro⟩, True.intro⟩, step304040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135092 : Forces 13 101 11 [1,7,0,3,10,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step211475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211476⟩, True.intro⟩, True.intro⟩, step211477⟩, True.intro⟩, True.intro⟩, step211478⟩, step211479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211480 : Forces 13 101 12 [1,7,0,3,0,10,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211481 : Forces 13 101 12 [1,7,11,3,0,10,5,9,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step211482 : Forces 13 101 12 [1,7,0,3,11,10,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step304041 : Forces 13 101 13 [1,7,0,3,0,10,5,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304042 : Forces 13 101 13 [1,7,12,3,0,10,5,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step304043 : Forces 13 101 13 [1,7,0,3,12,10,5,9,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step377388 : Forces 13 101 14 [1,7,0,3,0,10,5,9,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377389 : Forces 13 101 14 [1,7,13,3,0,10,5,9,11,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377390 : Forces 13 101 14 [1,7,0,3,13,10,5,9,11,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step304044 : Forces 13 101 13 [1,7,0,3,0,10,5,9,11,12,4,2] [] Required := by
  refine splitGap ?_ step377388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377389⟩, True.intro⟩, step377390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211483 : Forces 13 101 12 [1,7,0,3,0,10,5,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step304041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304042⟩, True.intro⟩, step304043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211484 : Forces 13 101 12 [1,7,0,3,0,10,5,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135093 : Forces 13 101 11 [1,7,0,3,0,10,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step211480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211481⟩, True.intro⟩, step211482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211483⟩, step211484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211485 : Forces 13 101 12 [1,7,0,3,0,0,5,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211486 : Forces 13 101 12 [1,7,11,3,0,0,5,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step211487 : Forces 13 101 12 [1,7,0,3,11,0,5,9,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step304045 : Forces 13 101 13 [1,7,0,3,0,11,5,9,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304046 : Forces 13 101 13 [1,7,12,3,0,11,5,9,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step377391 : Forces 13 101 14 [1,7,0,3,12,11,5,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377392 : Forces 13 101 14 [1,7,13,3,12,11,5,9,10,0,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step377393 : Forces 13 101 14 [1,7,0,3,12,11,5,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304047 : Forces 13 101 13 [1,7,0,3,12,11,5,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step377391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304048 : Forces 13 101 13 [1,7,0,3,0,11,5,9,10,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211488 : Forces 13 101 12 [1,7,0,3,0,11,5,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step304045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304046⟩, True.intro⟩, step304047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211489 : Forces 13 101 12 [1,7,0,3,0,0,5,9,10,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step135094 : Forces 13 101 11 [1,7,0,3,0,0,5,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step211485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211486⟩, True.intro⟩, step211487⟩, step211488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135095 : Forces 13 101 11 [1,7,0,3,0,0,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75215 : Forces 13 101 10 [1,7,0,3,0,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step135090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135091⟩, True.intro⟩, step135092⟩, step135093⟩, True.intro⟩, True.intro⟩, step135094⟩, step135095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135096 : Forces 13 101 11 [1,7,0,3,0,0,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211490 : Forces 13 101 12 [1,7,10,3,0,0,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step211491 : Forces 13 101 12 [1,7,10,3,11,0,5,0,9,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304049 : Forces 13 101 13 [1,7,10,3,0,11,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304050 : Forces 13 101 13 [1,7,10,3,12,11,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step304051 : Forces 13 101 13 [1,7,10,3,0,11,5,12,9,0,4,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step304052 : Forces 13 101 13 [1,7,10,3,0,11,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step211492 : Forces 13 101 12 [1,7,10,3,0,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step304049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304050⟩, True.intro⟩, True.intro⟩, step304051⟩, True.intro⟩, step304052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211493 : Forces 13 101 12 [1,7,10,3,0,0,5,11,9,0,4,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step211494 : Forces 13 101 12 [1,7,10,3,0,0,5,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step135097 : Forces 13 101 11 [1,7,10,3,0,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step211490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211491⟩, step211492⟩, True.intro⟩, step211493⟩, True.intro⟩, step211494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211495 : Forces 13 101 12 [1,7,0,3,10,0,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211496 : Forces 13 101 12 [1,7,11,3,10,0,5,0,9,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304053 : Forces 13 101 13 [1,7,0,3,10,11,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304054 : Forces 13 101 13 [1,7,12,3,10,11,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step304055 : Forces 13 101 13 [1,7,0,3,10,11,5,12,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step304056 : Forces 13 101 13 [1,7,0,3,10,11,5,0,9,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211497 : Forces 13 101 12 [1,7,0,3,10,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step304053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304055⟩, True.intro⟩, step304056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304057 : Forces 13 101 13 [1,7,0,3,10,0,5,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304058 : Forces 13 101 13 [1,7,12,3,10,0,5,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step304059 : Forces 13 101 13 [1,7,0,3,10,12,5,11,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304060 : Forces 13 101 13 [1,7,0,3,10,0,5,11,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211498 : Forces 13 101 12 [1,7,0,3,10,0,5,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step304057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304058⟩, True.intro⟩, True.intro⟩, step304059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304061 : Forces 13 101 13 [1,7,0,3,10,0,5,0,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304062 : Forces 13 101 13 [1,7,12,3,10,0,5,0,9,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304063 : Forces 13 101 13 [1,7,0,3,10,12,5,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304064 : Forces 13 101 13 [1,7,0,3,10,0,5,12,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step211499 : Forces 13 101 12 [1,7,0,3,10,0,5,0,9,11,4,2] [] Required := by
  refine splitGap ?_ step304061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304062⟩, True.intro⟩, True.intro⟩, step304063⟩, True.intro⟩, step304064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135098 : Forces 13 101 11 [1,7,0,3,10,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step211495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211496⟩, True.intro⟩, True.intro⟩, step211497⟩, True.intro⟩, step211498⟩, True.intro⟩, step211499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211500 : Forces 13 101 12 [1,7,0,3,0,10,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step304065 : Forces 13 101 13 [1,7,11,3,0,10,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304066 : Forces 13 101 13 [1,7,11,3,12,10,5,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step304067 : Forces 13 101 13 [1,7,11,3,0,10,5,12,9,0,4,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step304068 : Forces 13 101 13 [1,7,11,3,0,10,5,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211501 : Forces 13 101 12 [1,7,11,3,0,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step304065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304066⟩, True.intro⟩, True.intro⟩, step304067⟩, True.intro⟩, step304068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304069 : Forces 13 101 13 [1,7,0,3,11,10,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304070 : Forces 13 101 13 [1,7,12,3,11,10,5,0,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step304071 : Forces 13 101 13 [1,7,0,3,11,10,5,12,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step304072 : Forces 13 101 13 [1,7,0,3,11,10,5,0,9,12,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step211502 : Forces 13 101 12 [1,7,0,3,11,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step304069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304071⟩, True.intro⟩, step304072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304073 : Forces 13 101 13 [1,7,0,3,0,10,5,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304074 : Forces 13 101 13 [1,7,12,3,0,10,5,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step304075 : Forces 13 101 13 [1,7,0,3,12,10,5,11,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304076 : Forces 13 101 13 [1,7,0,3,0,10,5,11,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211503 : Forces 13 101 12 [1,7,0,3,0,10,5,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step304073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304074⟩, True.intro⟩, step304075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211504 : Forces 13 101 12 [1,7,0,3,0,10,5,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135099 : Forces 13 101 11 [1,7,0,3,0,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step211500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211501⟩, True.intro⟩, step211502⟩, True.intro⟩, True.intro⟩, step211503⟩, True.intro⟩, step211504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211505 : Forces 13 101 12 [1,7,0,3,0,0,5,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211506 : Forces 13 101 12 [1,7,11,3,0,0,5,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step304077 : Forces 13 101 13 [1,7,0,3,11,0,5,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304078 : Forces 13 101 13 [1,7,12,3,11,0,5,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step377394 : Forces 13 101 14 [1,7,0,3,11,12,5,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377395 : Forces 13 101 14 [1,7,13,3,11,12,5,10,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step377396 : Forces 13 101 14 [1,7,0,3,11,12,5,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304079 : Forces 13 101 13 [1,7,0,3,11,12,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step377394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304080 : Forces 13 101 13 [1,7,0,3,11,0,5,10,9,12,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step211507 : Forces 13 101 12 [1,7,0,3,11,0,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step304077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304078⟩, True.intro⟩, True.intro⟩, step304079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304081 : Forces 13 101 13 [1,7,0,3,0,11,5,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304082 : Forces 13 101 13 [1,7,12,3,0,11,5,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step304083 : Forces 13 101 13 [1,7,0,3,12,11,5,10,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304084 : Forces 13 101 13 [1,7,0,3,0,11,5,10,9,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211508 : Forces 13 101 12 [1,7,0,3,0,11,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step304081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304082⟩, True.intro⟩, step304083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211509 : Forces 13 101 12 [1,7,0,3,0,0,5,10,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135100 : Forces 13 101 11 [1,7,0,3,0,0,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step211505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211506⟩, True.intro⟩, step211507⟩, step211508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211510 : Forces 13 101 12 [1,7,0,3,0,0,5,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211511 : Forces 13 101 12 [1,7,11,3,0,0,5,0,9,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211512 : Forces 13 101 12 [1,7,0,3,11,0,5,0,9,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211513 : Forces 13 101 12 [1,7,0,3,0,11,5,0,9,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step211514 : Forces 13 101 12 [1,7,0,3,0,0,5,11,9,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step135101 : Forces 13 101 11 [1,7,0,3,0,0,5,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step211510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211511⟩, True.intro⟩, step211512⟩, step211513⟩, True.intro⟩, step211514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75216 : Forces 13 101 10 [1,7,0,3,0,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step135096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135097⟩, True.intro⟩, step135098⟩, step135099⟩, True.intro⟩, step135100⟩, True.intro⟩, step135101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135102 : Forces 13 101 11 [1,7,0,3,0,0,5,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step135103 : Forces 13 101 11 [1,7,10,3,0,0,5,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step135104 : Forces 13 101 11 [1,7,0,3,10,0,5,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135105 : Forces 13 101 11 [1,7,0,3,0,10,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step135106 : Forces 13 101 11 [1,7,0,3,0,0,5,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step211515 : Forces 13 101 12 [1,7,0,3,0,0,5,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211516 : Forces 13 101 12 [1,7,11,3,0,0,5,0,10,9,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step304085 : Forces 13 101 13 [1,7,0,3,11,0,5,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304086 : Forces 13 101 13 [1,7,12,3,11,0,5,0,10,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step304087 : Forces 13 101 13 [1,7,0,3,11,12,5,0,10,9,4,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step304088 : Forces 13 101 13 [1,7,0,3,11,0,5,12,10,9,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step211517 : Forces 13 101 12 [1,7,0,3,11,0,5,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step304085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304086⟩, True.intro⟩, True.intro⟩, step304087⟩, True.intro⟩, step304088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304089 : Forces 13 101 13 [1,7,0,3,0,11,5,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step304090 : Forces 13 101 13 [1,7,12,3,0,11,5,0,10,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step304091 : Forces 13 101 13 [1,7,0,3,12,11,5,0,10,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step304092 : Forces 13 101 13 [1,7,0,3,0,11,5,12,10,9,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211518 : Forces 13 101 12 [1,7,0,3,0,11,5,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step304089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304090⟩, True.intro⟩, step304091⟩, True.intro⟩, True.intro⟩, step304092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211519 : Forces 13 101 12 [1,7,0,3,0,0,5,11,10,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step135107 : Forces 13 101 11 [1,7,0,3,0,0,5,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step211515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211516⟩, True.intro⟩, step211517⟩, step211518⟩, True.intro⟩, step211519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75217 : Forces 13 101 10 [1,7,0,3,0,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step135102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135103⟩, True.intro⟩, step135104⟩, step135105⟩, True.intro⟩, step135106⟩, step135107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35318 : Forces 13 101 9 [1,7,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step75211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75212⟩, True.intro⟩, step75213⟩, step75214⟩, True.intro⟩, step75215⟩, step75216⟩, step75217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15801 : Forces 13 101 8 [1,7,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step35318
  decide +kernel

end Pure13L101
