import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33258 : Forces 13 101 9 [1,3,0,0,0,0,6,0,5,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33259 : Forces 13 101 9 [1,3,8,0,0,0,6,0,5,7,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71454 : Forces 13 101 10 [1,3,0,8,0,0,6,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71455 : Forces 13 101 10 [1,3,9,8,0,0,6,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129600 : Forces 13 101 11 [1,3,0,8,9,0,6,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129601 : Forces 13 101 11 [1,3,10,8,9,0,6,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step204464 : Forces 13 101 12 [1,3,0,8,9,10,6,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204465 : Forces 13 101 12 [1,3,11,8,9,10,6,0,5,7,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step204466 : Forces 13 101 12 [1,3,0,8,9,10,6,11,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204467 : Forces 13 101 12 [1,3,0,8,9,10,6,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step129602 : Forces 13 101 11 [1,3,0,8,9,10,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204466⟩, True.intro⟩, True.intro⟩, step204467⟩, True.intro⟩
  decide +kernel

theorem step129603 : Forces 13 101 11 [1,3,0,8,9,0,6,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129604 : Forces 13 101 11 [1,3,0,8,9,0,6,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71456 : Forces 13 101 10 [1,3,0,8,9,0,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129601⟩, True.intro⟩, True.intro⟩, step129602⟩, True.intro⟩, step129603⟩, True.intro⟩, True.intro⟩, step129604⟩, True.intro⟩
  decide +kernel

theorem step71457 : Forces 13 101 10 [1,3,0,8,0,9,6,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71458 : Forces 13 101 10 [1,3,0,8,0,0,6,9,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129605 : Forces 13 101 11 [1,3,0,8,0,0,6,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step129606 : Forces 13 101 11 [1,3,10,8,0,0,6,0,5,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step129607 : Forces 13 101 11 [1,3,0,8,10,0,6,0,5,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step129608 : Forces 13 101 11 [1,3,0,8,0,10,6,0,5,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step129609 : Forces 13 101 11 [1,3,0,8,0,0,6,10,5,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step71459 : Forces 13 101 10 [1,3,0,8,0,0,6,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129606⟩, True.intro⟩, step129607⟩, step129608⟩, True.intro⟩, step129609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33260 : Forces 13 101 9 [1,3,0,8,0,0,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71455⟩, True.intro⟩, step71456⟩, step71457⟩, True.intro⟩, step71458⟩, True.intro⟩, True.intro⟩, step71459⟩, True.intro⟩
  decide +kernel

theorem step71460 : Forces 13 101 10 [1,3,0,0,8,0,6,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71461 : Forces 13 101 10 [1,3,9,0,8,0,6,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129610 : Forces 13 101 11 [1,3,0,9,8,0,6,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129611 : Forces 13 101 11 [1,3,10,9,8,0,6,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step204468 : Forces 13 101 12 [1,3,0,9,8,10,6,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204469 : Forces 13 101 12 [1,3,11,9,8,10,6,0,5,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step204470 : Forces 13 101 12 [1,3,0,9,8,10,6,11,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204471 : Forces 13 101 12 [1,3,0,9,8,10,6,0,5,7,11,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129612 : Forces 13 101 11 [1,3,0,9,8,10,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204470⟩, True.intro⟩, True.intro⟩, step204471⟩, True.intro⟩
  decide +kernel

theorem step129613 : Forces 13 101 11 [1,3,0,9,8,0,6,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129614 : Forces 13 101 11 [1,3,0,9,8,0,6,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71462 : Forces 13 101 10 [1,3,0,9,8,0,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129611⟩, True.intro⟩, True.intro⟩, step129612⟩, True.intro⟩, step129613⟩, True.intro⟩, True.intro⟩, step129614⟩, True.intro⟩
  decide +kernel

theorem step129615 : Forces 13 101 11 [1,3,0,0,8,9,6,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step204472 : Forces 13 101 12 [1,3,10,0,8,9,6,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step204473 : Forces 13 101 12 [1,3,10,11,8,9,6,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step204474 : Forces 13 101 12 [1,3,10,0,8,9,6,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204475 : Forces 13 101 12 [1,3,10,0,8,9,6,0,5,7,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129616 : Forces 13 101 11 [1,3,10,0,8,9,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204474⟩, True.intro⟩, True.intro⟩, step204475⟩, True.intro⟩
  decide +kernel

theorem step204476 : Forces 13 101 12 [1,3,0,10,8,9,6,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204477 : Forces 13 101 12 [1,3,11,10,8,9,6,0,5,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step204478 : Forces 13 101 12 [1,3,0,10,8,9,6,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204479 : Forces 13 101 12 [1,3,0,10,8,9,6,0,5,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129617 : Forces 13 101 11 [1,3,0,10,8,9,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204478⟩, True.intro⟩, True.intro⟩, step204479⟩, True.intro⟩
  decide +kernel

theorem step129618 : Forces 13 101 11 [1,3,0,0,8,9,6,10,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129619 : Forces 13 101 11 [1,3,0,0,8,9,6,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71463 : Forces 13 101 10 [1,3,0,0,8,9,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129616⟩, step129617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129618⟩, True.intro⟩, True.intro⟩, step129619⟩, True.intro⟩
  decide +kernel

theorem step71464 : Forces 13 101 10 [1,3,0,0,8,0,6,9,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step129620 : Forces 13 101 11 [1,3,0,0,8,0,6,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129621 : Forces 13 101 11 [1,3,10,0,8,0,6,0,5,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x990838f1cc5162106)] ?_
  decide +kernel

theorem step129622 : Forces 13 101 11 [1,3,0,10,8,0,6,0,5,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step129623 : Forces 13 101 11 [1,3,0,0,8,10,6,0,5,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step129624 : Forces 13 101 11 [1,3,0,0,8,0,6,10,5,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step71465 : Forces 13 101 10 [1,3,0,0,8,0,6,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129621⟩, step129622⟩, True.intro⟩, step129623⟩, True.intro⟩, step129624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33261 : Forces 13 101 9 [1,3,0,0,8,0,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71461⟩, step71462⟩, True.intro⟩, step71463⟩, True.intro⟩, step71464⟩, True.intro⟩, True.intro⟩, step71465⟩, True.intro⟩
  decide +kernel

theorem step71466 : Forces 13 101 10 [1,3,0,0,0,8,6,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71467 : Forces 13 101 10 [1,3,9,0,0,8,6,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step71468 : Forces 13 101 10 [1,3,0,9,0,8,6,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129625 : Forces 13 101 11 [1,3,0,0,9,8,6,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129626 : Forces 13 101 11 [1,3,10,0,9,8,6,0,5,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step204480 : Forces 13 101 12 [1,3,0,10,9,8,6,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204481 : Forces 13 101 12 [1,3,11,10,9,8,6,0,5,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204482 : Forces 13 101 12 [1,3,0,10,9,8,6,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204483 : Forces 13 101 12 [1,3,0,10,9,8,6,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step129627 : Forces 13 101 11 [1,3,0,10,9,8,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204482⟩, True.intro⟩, True.intro⟩, step204483⟩, True.intro⟩
  decide +kernel

theorem step129628 : Forces 13 101 11 [1,3,0,0,9,8,6,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step129629 : Forces 13 101 11 [1,3,0,0,9,8,6,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71469 : Forces 13 101 10 [1,3,0,0,9,8,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129626⟩, step129627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129628⟩, True.intro⟩, True.intro⟩, step129629⟩, True.intro⟩
  decide +kernel

theorem step71470 : Forces 13 101 10 [1,3,0,0,0,8,6,9,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71471 : Forces 13 101 10 [1,3,0,0,0,8,6,0,5,7,9,2] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step33262 : Forces 13 101 9 [1,3,0,0,0,8,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71467⟩, step71468⟩, step71469⟩, True.intro⟩, True.intro⟩, step71470⟩, True.intro⟩, True.intro⟩, step71471⟩, True.intro⟩
  decide +kernel

theorem step33263 : Forces 13 101 9 [1,3,0,0,0,0,6,8,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step33264 : Forces 13 101 9 [1,3,0,0,0,0,6,0,5,7,8,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cb24418818c2),(1,p 0x6962108)] ?_
  decide +kernel

theorem step14673 : Forces 13 101 8 [1,3,0,0,0,0,6,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step33258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33259⟩, step33260⟩, step33261⟩, step33262⟩, True.intro⟩, step33263⟩, True.intro⟩, True.intro⟩, step33264⟩, True.intro⟩
  decide +kernel

end Pure13L101
