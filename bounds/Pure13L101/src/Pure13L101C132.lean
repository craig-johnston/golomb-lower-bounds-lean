import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23859 : Forces 13 101 9 [1,2,0,0,0,0,5,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23860 : Forces 13 101 9 [1,2,8,0,0,0,5,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53316 : Forces 13 101 10 [1,2,0,8,0,0,5,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53317 : Forces 13 101 10 [1,2,9,8,0,0,5,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53318 : Forces 13 101 10 [1,2,0,8,9,0,5,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step104331 : Forces 13 101 11 [1,2,0,8,0,9,5,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104332 : Forces 13 101 11 [1,2,10,8,0,9,5,0,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257448 : Forces 13 101 13 [1,2,0,8,10,9,5,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step257449 : Forces 13 101 13 [1,2,12,8,10,9,5,0,0,6,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257450 : Forces 13 101 13 [1,2,0,8,10,9,5,12,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step257451 : Forces 13 101 13 [1,2,0,8,10,9,5,0,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169767 : Forces 13 101 12 [1,2,0,8,10,9,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step257448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257450⟩, step257451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104333 : Forces 13 101 11 [1,2,0,8,10,9,5,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169767
  decide +kernel

theorem step257452 : Forces 13 101 13 [1,2,0,8,0,9,5,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257453 : Forces 13 101 13 [1,2,12,8,0,9,5,10,0,6,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step444608 : Forces 13 101 17 [1,2,0,8,12,9,5,10,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444609 : Forces 13 101 17 [1,2,16,8,12,9,5,10,0,6,7,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step444610 : Forces 13 101 17 [1,2,0,8,12,9,5,10,16,6,7,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step432532 : Forces 13 101 16 [1,2,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step444608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404671 : Forces 13 101 15 [1,2,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step432532
  decide +kernel

theorem step350629 : Forces 13 101 14 [1,2,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step404671
  decide +kernel

theorem step257454 : Forces 13 101 13 [1,2,0,8,12,9,5,10,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350629
  decide +kernel

theorem step257455 : Forces 13 101 13 [1,2,0,8,0,9,5,10,12,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169768 : Forces 13 101 12 [1,2,0,8,0,9,5,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step257452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257453⟩, True.intro⟩, step257454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104334 : Forces 13 101 11 [1,2,0,8,0,9,5,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169768
  decide +kernel

theorem step104335 : Forces 13 101 11 [1,2,0,8,0,9,5,0,10,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53319 : Forces 13 101 10 [1,2,0,8,0,9,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step104331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104332⟩, True.intro⟩, step104333⟩, True.intro⟩, True.intro⟩, step104334⟩, step104335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104336 : Forces 13 101 11 [1,2,0,8,0,0,5,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104337 : Forces 13 101 11 [1,2,10,8,0,0,5,9,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257456 : Forces 13 101 13 [1,2,0,8,10,0,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257457 : Forces 13 101 13 [1,2,12,8,10,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257458 : Forces 13 101 13 [1,2,0,8,10,12,5,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257459 : Forces 13 101 13 [1,2,0,8,10,0,5,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169769 : Forces 13 101 12 [1,2,0,8,10,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step257456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257457⟩, True.intro⟩, True.intro⟩, step257458⟩, True.intro⟩, True.intro⟩, step257459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104338 : Forces 13 101 11 [1,2,0,8,10,0,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169769
  decide +kernel

theorem step257460 : Forces 13 101 13 [1,2,0,8,0,10,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257461 : Forces 13 101 13 [1,2,12,8,0,10,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step444611 : Forces 13 101 17 [1,2,0,8,12,10,5,9,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444612 : Forces 13 101 17 [1,2,16,8,12,10,5,9,0,6,7,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step444613 : Forces 13 101 17 [1,2,0,8,12,10,5,9,16,6,7,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step432533 : Forces 13 101 16 [1,2,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step444611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404672 : Forces 13 101 15 [1,2,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step432533
  decide +kernel

theorem step350630 : Forces 13 101 14 [1,2,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step404672
  decide +kernel

theorem step257462 : Forces 13 101 13 [1,2,0,8,12,10,5,9,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350630
  decide +kernel

theorem step257463 : Forces 13 101 13 [1,2,0,8,0,10,5,9,12,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169770 : Forces 13 101 12 [1,2,0,8,0,10,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step257460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257461⟩, True.intro⟩, step257462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104339 : Forces 13 101 11 [1,2,0,8,0,10,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169770
  decide +kernel

theorem step104340 : Forces 13 101 11 [1,2,0,8,0,0,5,9,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53320 : Forces 13 101 10 [1,2,0,8,0,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step104336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104337⟩, True.intro⟩, step104338⟩, step104339⟩, True.intro⟩, True.intro⟩, step104340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104341 : Forces 13 101 11 [1,2,0,8,0,0,5,0,9,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step104342 : Forces 13 101 11 [1,2,10,8,0,0,5,0,9,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257464 : Forces 13 101 13 [1,2,0,8,10,0,5,0,9,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257465 : Forces 13 101 13 [1,2,12,8,10,0,5,0,9,6,7,4] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step257466 : Forces 13 101 13 [1,2,0,8,10,12,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257467 : Forces 13 101 13 [1,2,0,8,10,0,5,12,9,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step169771 : Forces 13 101 12 [1,2,0,8,10,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step257464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257465⟩, True.intro⟩, True.intro⟩, step257466⟩, True.intro⟩, step257467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104343 : Forces 13 101 11 [1,2,0,8,10,0,5,0,9,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169771
  decide +kernel

theorem step104344 : Forces 13 101 11 [1,2,0,8,0,10,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step104345 : Forces 13 101 11 [1,2,0,8,0,0,5,10,9,6,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step53321 : Forces 13 101 10 [1,2,0,8,0,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step104341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104342⟩, True.intro⟩, step104343⟩, step104344⟩, True.intro⟩, step104345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23861 : Forces 13 101 9 [1,2,0,8,0,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step53316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53317⟩, True.intro⟩, step53318⟩, step53319⟩, True.intro⟩, step53320⟩, step53321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53322 : Forces 13 101 10 [1,2,0,0,8,0,5,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53323 : Forces 13 101 10 [1,2,9,0,8,0,5,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53324 : Forces 13 101 10 [1,2,0,9,8,0,5,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step53325 : Forces 13 101 10 [1,2,0,0,8,9,5,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step104346 : Forces 13 101 11 [1,2,0,0,8,0,5,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104347 : Forces 13 101 11 [1,2,10,0,8,0,5,9,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257468 : Forces 13 101 13 [1,2,0,10,8,0,5,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257469 : Forces 13 101 13 [1,2,12,10,8,0,5,9,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257470 : Forces 13 101 13 [1,2,0,10,8,12,5,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257471 : Forces 13 101 13 [1,2,0,10,8,0,5,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169772 : Forces 13 101 12 [1,2,0,10,8,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step257468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257469⟩, True.intro⟩, True.intro⟩, step257470⟩, True.intro⟩, True.intro⟩, step257471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104348 : Forces 13 101 11 [1,2,0,10,8,0,5,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169772
  decide +kernel

theorem step104349 : Forces 13 101 11 [1,2,0,0,8,10,5,9,0,6,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step104350 : Forces 13 101 11 [1,2,0,0,8,0,5,9,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53326 : Forces 13 101 10 [1,2,0,0,8,0,5,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step104346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104347⟩, step104348⟩, True.intro⟩, step104349⟩, True.intro⟩, True.intro⟩, step104350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104351 : Forces 13 101 11 [1,2,0,0,8,0,5,0,9,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104352 : Forces 13 101 11 [1,2,10,0,8,0,5,0,9,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257472 : Forces 13 101 13 [1,2,0,10,8,0,5,0,9,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257473 : Forces 13 101 13 [1,2,12,10,8,0,5,0,9,6,7,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step257474 : Forces 13 101 13 [1,2,0,10,8,12,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257475 : Forces 13 101 13 [1,2,0,10,8,0,5,12,9,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step169773 : Forces 13 101 12 [1,2,0,10,8,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step257472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257473⟩, True.intro⟩, True.intro⟩, step257474⟩, True.intro⟩, step257475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104353 : Forces 13 101 11 [1,2,0,10,8,0,5,0,9,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169773
  decide +kernel

theorem step104354 : Forces 13 101 11 [1,2,0,0,8,10,5,0,9,6,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step104355 : Forces 13 101 11 [1,2,0,0,8,0,5,10,9,6,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step53327 : Forces 13 101 10 [1,2,0,0,8,0,5,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step104351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104352⟩, step104353⟩, True.intro⟩, step104354⟩, True.intro⟩, step104355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23862 : Forces 13 101 9 [1,2,0,0,8,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step53322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53323⟩, step53324⟩, True.intro⟩, step53325⟩, True.intro⟩, step53326⟩, step53327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23863 : Forces 13 101 9 [1,2,0,0,0,8,5,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step23864 : Forces 13 101 9 [1,2,0,0,0,0,5,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step53328 : Forces 13 101 10 [1,2,0,0,0,0,5,0,8,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step53329 : Forces 13 101 10 [1,2,9,0,0,0,5,0,8,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53330 : Forces 13 101 10 [1,2,0,9,0,0,5,0,8,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step104356 : Forces 13 101 11 [1,2,0,0,9,0,5,0,8,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104357 : Forces 13 101 11 [1,2,10,0,9,0,5,0,8,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257476 : Forces 13 101 13 [1,2,0,10,9,0,5,0,8,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257477 : Forces 13 101 13 [1,2,12,10,9,0,5,0,8,6,7,4] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step257478 : Forces 13 101 13 [1,2,0,10,9,12,5,0,8,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257479 : Forces 13 101 13 [1,2,0,10,9,0,5,12,8,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step169774 : Forces 13 101 12 [1,2,0,10,9,0,5,0,8,6,7,4] [] Required := by
  refine splitGap ?_ step257476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257477⟩, True.intro⟩, True.intro⟩, step257478⟩, True.intro⟩, step257479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104358 : Forces 13 101 11 [1,2,0,10,9,0,5,0,8,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169774
  decide +kernel

theorem step104359 : Forces 13 101 11 [1,2,0,0,9,10,5,0,8,6,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step104360 : Forces 13 101 11 [1,2,0,0,9,0,5,10,8,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53331 : Forces 13 101 10 [1,2,0,0,9,0,5,0,8,6,7,4] [] Required := by
  refine splitGap ?_ step104356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104357⟩, step104358⟩, True.intro⟩, step104359⟩, True.intro⟩, step104360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53332 : Forces 13 101 10 [1,2,0,0,0,9,5,0,8,6,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step53333 : Forces 13 101 10 [1,2,0,0,0,0,5,9,8,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23865 : Forces 13 101 9 [1,2,0,0,0,0,5,0,8,6,7,4] [] Required := by
  refine splitGap ?_ step53328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53329⟩, step53330⟩, step53331⟩, step53332⟩, True.intro⟩, step53333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10876 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step23859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23860⟩, step23861⟩, step23862⟩, step23863⟩, True.intro⟩, step23864⟩, step23865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10877 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10878 : Forces 13 101 8 [1,2,7,0,0,0,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
