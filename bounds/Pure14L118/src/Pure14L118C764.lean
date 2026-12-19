import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37576 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step37577 : Forces 14 118 11 [1,6,10,4,0,0,0,8,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37578 : Forces 14 118 11 [1,6,0,4,10,0,0,8,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step70768 : Forces 14 118 12 [1,6,0,4,0,10,0,8,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70769 : Forces 14 118 12 [1,6,11,4,0,10,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0x36b94941320e61a3148),(834,p 0x36a92941320e61a3148),(1666,p 0x12948739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step70770 : Forces 14 118 12 [1,6,0,4,11,10,0,8,0,0,9,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step152341 : Forces 14 118 14 [1,6,0,4,0,10,11,8,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152342 : Forces 14 118 14 [1,6,13,4,0,10,11,8,0,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152343 : Forces 14 118 14 [1,6,0,4,13,10,11,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152344 : Forces 14 118 14 [1,6,0,4,0,10,11,8,13,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152345 : Forces 14 118 14 [1,6,0,4,0,10,11,8,0,13,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step117447 : Forces 14 118 13 [1,6,0,4,0,10,11,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step152341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152342⟩, True.intro⟩, step152343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152344⟩, step152345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70771 : Forces 14 118 12 [1,6,0,4,0,10,11,8,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117447
  decide +kernel

theorem step152346 : Forces 14 118 14 [1,6,0,4,0,10,0,8,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152347 : Forces 14 118 14 [1,6,13,4,0,10,0,8,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step178501 : Forces 14 118 16 [1,6,0,4,13,10,0,8,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step178502 : Forces 14 118 16 [1,6,15,4,13,10,0,8,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178503 : Forces 14 118 16 [1,6,0,4,13,10,15,8,11,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step178504 : Forces 14 118 16 [1,6,0,4,13,10,0,8,11,15,9,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step169481 : Forces 14 118 15 [1,6,0,4,13,10,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178503⟩, True.intro⟩, True.intro⟩, step178504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152348 : Forces 14 118 14 [1,6,0,4,13,10,0,8,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169481
  decide +kernel

theorem step178505 : Forces 14 118 16 [1,6,0,4,0,10,13,8,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178506 : Forces 14 118 16 [1,6,15,4,0,10,13,8,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178507 : Forces 14 118 16 [1,6,0,4,15,10,13,8,11,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178508 : Forces 14 118 16 [1,6,0,4,0,10,13,8,11,15,9,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step169482 : Forces 14 118 15 [1,6,0,4,0,10,13,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178506⟩, True.intro⟩, step178507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152349 : Forces 14 118 14 [1,6,0,4,0,10,13,8,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169482
  decide +kernel

theorem step152350 : Forces 14 118 14 [1,6,0,4,0,10,0,8,11,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step117448 : Forces 14 118 13 [1,6,0,4,0,10,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152347⟩, True.intro⟩, step152348⟩, True.intro⟩, step152349⟩, True.intro⟩, True.intro⟩, step152350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70772 : Forces 14 118 12 [1,6,0,4,0,10,0,8,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117448
  decide +kernel

theorem step70773 : Forces 14 118 12 [1,6,0,4,0,10,0,8,0,11,9,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37579 : Forces 14 118 11 [1,6,0,4,0,10,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70769⟩, True.intro⟩, step70770⟩, True.intro⟩, step70771⟩, True.intro⟩, step70772⟩, step70773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70774 : Forces 14 118 12 [1,6,0,4,0,0,10,8,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70775 : Forces 14 118 12 [1,6,11,4,0,0,10,8,0,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70776 : Forces 14 118 12 [1,6,0,4,11,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step152351 : Forces 14 118 14 [1,6,0,4,0,11,10,8,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152352 : Forces 14 118 14 [1,6,13,4,0,11,10,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e3148),(1428,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step152353 : Forces 14 118 14 [1,6,0,4,13,11,10,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152354 : Forces 14 118 14 [1,6,0,4,0,11,10,8,13,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152355 : Forces 14 118 14 [1,6,0,4,0,11,10,8,0,13,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step117449 : Forces 14 118 13 [1,6,0,4,0,11,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step152351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152352⟩, True.intro⟩, step152353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152354⟩, step152355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70777 : Forces 14 118 12 [1,6,0,4,0,11,10,8,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117449
  decide +kernel

theorem step152356 : Forces 14 118 14 [1,6,0,4,0,0,10,8,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152357 : Forces 14 118 14 [1,6,13,4,0,0,10,8,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152358 : Forces 14 118 14 [1,6,0,4,13,0,10,8,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step178509 : Forces 14 118 16 [1,6,0,4,0,13,10,8,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178510 : Forces 14 118 16 [1,6,15,4,0,13,10,8,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178511 : Forces 14 118 16 [1,6,0,4,15,13,10,8,11,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178512 : Forces 14 118 16 [1,6,0,4,0,13,10,8,11,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169483 : Forces 14 118 15 [1,6,0,4,0,13,10,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178510⟩, True.intro⟩, step178511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152359 : Forces 14 118 14 [1,6,0,4,0,13,10,8,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169483
  decide +kernel

theorem step152360 : Forces 14 118 14 [1,6,0,4,0,0,10,8,11,13,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x9a231482c518820c2)] ?_
  decide +kernel

theorem step117450 : Forces 14 118 13 [1,6,0,4,0,0,10,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152357⟩, True.intro⟩, step152358⟩, step152359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70778 : Forces 14 118 12 [1,6,0,4,0,0,10,8,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117450
  decide +kernel

theorem step70779 : Forces 14 118 12 [1,6,0,4,0,0,10,8,0,11,9,3,2] [] Required := by
  refine priced 9997 [(333,p 0xd9a940a49c9a2414834518828c2),(667,p 0xb94940949c89e31482c418820c2),(333,p 0xa94940949c89e314824418820c2),(334,p 0x1a294a)] ?_
  decide +kernel

theorem step37580 : Forces 14 118 11 [1,6,0,4,0,0,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70775⟩, True.intro⟩, step70776⟩, step70777⟩, True.intro⟩, True.intro⟩, step70778⟩, step70779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70780 : Forces 14 118 12 [1,6,0,4,0,0,0,8,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step70781 : Forces 14 118 12 [1,6,11,4,0,0,0,8,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70782 : Forces 14 118 12 [1,6,0,4,11,0,0,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52943c631818c6)] ?_
  decide +kernel

theorem step152361 : Forces 14 118 14 [1,6,0,4,0,11,0,8,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152362 : Forces 14 118 14 [1,6,13,4,0,11,0,8,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step178513 : Forces 14 118 16 [1,6,0,4,13,11,0,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step178514 : Forces 14 118 16 [1,6,15,4,13,11,0,8,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b29492241cc),(1428,p 0x2d4a2239cc)] ?_
  decide +kernel

theorem step183788 : Forces 14 118 17 [1,6,0,4,13,11,15,8,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183789 : Forces 14 118 17 [1,6,16,4,13,11,15,8,10,0,9,3,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step183790 : Forces 14 118 17 [1,6,0,4,13,11,15,8,10,16,9,3,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step178515 : Forces 14 118 16 [1,6,0,4,13,11,15,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step183788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178516 : Forces 14 118 16 [1,6,0,4,13,11,0,8,10,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step169484 : Forces 14 118 15 [1,6,0,4,13,11,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178515⟩, True.intro⟩, True.intro⟩, step178516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152363 : Forces 14 118 14 [1,6,0,4,13,11,0,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169484
  decide +kernel

theorem step178517 : Forces 14 118 16 [1,6,0,4,0,11,13,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178518 : Forces 14 118 16 [1,6,15,4,0,11,13,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step183791 : Forces 14 118 17 [1,6,0,4,15,11,13,8,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183792 : Forces 14 118 17 [1,6,16,4,15,11,13,8,10,0,9,3,2] [] Required := by
  refine collision 0 5 5 9 42 ?_
  decide +kernel

theorem step183793 : Forces 14 118 17 [1,6,0,4,15,11,13,8,10,16,9,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step178519 : Forces 14 118 16 [1,6,0,4,15,11,13,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step183791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178520 : Forces 14 118 16 [1,6,0,4,0,11,13,8,10,15,9,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step169485 : Forces 14 118 15 [1,6,0,4,0,11,13,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178518⟩, True.intro⟩, step178519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152364 : Forces 14 118 14 [1,6,0,4,0,11,13,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169485
  decide +kernel

theorem step152365 : Forces 14 118 14 [1,6,0,4,0,11,0,8,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117451 : Forces 14 118 13 [1,6,0,4,0,11,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152362⟩, True.intro⟩, step152363⟩, True.intro⟩, step152364⟩, True.intro⟩, True.intro⟩, step152365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70783 : Forces 14 118 12 [1,6,0,4,0,11,0,8,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117451
  decide +kernel

theorem step152366 : Forces 14 118 14 [1,6,0,4,0,0,11,8,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152367 : Forces 14 118 14 [1,6,13,4,0,0,11,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152368 : Forces 14 118 14 [1,6,0,4,13,0,11,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step178521 : Forces 14 118 16 [1,6,0,4,0,13,11,8,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178522 : Forces 14 118 16 [1,6,15,4,0,13,11,8,10,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178523 : Forces 14 118 16 [1,6,0,4,15,13,11,8,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step178524 : Forces 14 118 16 [1,6,0,4,0,13,11,8,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169486 : Forces 14 118 15 [1,6,0,4,0,13,11,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178522⟩, True.intro⟩, step178523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152369 : Forces 14 118 14 [1,6,0,4,0,13,11,8,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169486
  decide +kernel

theorem step152370 : Forces 14 118 14 [1,6,0,4,0,0,11,8,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step117452 : Forces 14 118 13 [1,6,0,4,0,0,11,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152367⟩, True.intro⟩, step152368⟩, step152369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70784 : Forces 14 118 12 [1,6,0,4,0,0,11,8,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117452
  decide +kernel

theorem step70785 : Forces 14 118 12 [1,6,0,4,0,0,0,8,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37581 : Forces 14 118 11 [1,6,0,4,0,0,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step70780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70781⟩, True.intro⟩, step70782⟩, step70783⟩, step70784⟩, True.intro⟩, True.intro⟩, step70785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37582 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,10,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b35282a9a2414834518828c2),(790,p 0x1529282289a314824418820c2),(263,p 0x79a294a),(263,p 0x739c294a)] ?_
  decide +kernel

theorem step20272 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37577⟩, True.intro⟩, step37578⟩, step37579⟩, step37580⟩, True.intro⟩, step37581⟩, step37582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20273 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step20274 : Forces 14 118 10 [1,6,9,4,0,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(196,p 0xdb66a925554d31ca40e51862883142),(502,p 0xdb66a925534cf18a40a51852882942),(391,p 0x36a94a4934cf3452902946),(531,p 0x6d529492679e294a),(391,p 0x65529492679e294a),(168,p 0x5d529492679a294a),(391,p 0x294a2679a294a),(167,p 0x294a1e318c)] ?_
  decide +kernel

theorem step37583 : Forces 14 118 11 [1,6,0,4,9,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step37584 : Forces 14 118 11 [1,6,10,4,9,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step37585 : Forces 14 118 11 [1,6,0,4,9,10,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step37586 : Forces 14 118 11 [1,6,0,4,9,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492e520e4c8314398834518828c2),(1,p 0x6db35492a4a0e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step70786 : Forces 14 118 12 [1,6,0,4,9,0,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step70787 : Forces 14 118 12 [1,6,11,4,9,0,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70788 : Forces 14 118 12 [1,6,0,4,9,11,0,10,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117453 : Forces 14 118 13 [1,6,0,4,9,0,11,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117454 : Forces 14 118 13 [1,6,12,4,9,0,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117455 : Forces 14 118 13 [1,6,0,4,9,12,11,10,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step117456 : Forces 14 118 13 [1,6,0,4,9,0,11,10,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step169487 : Forces 14 118 15 [1,6,0,4,9,0,11,10,8,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169488 : Forces 14 118 15 [1,6,14,4,9,0,11,10,8,0,12,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step169489 : Forces 14 118 15 [1,6,0,4,9,14,11,10,8,0,12,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa48b520528e34518828c2),(1,p 0x6cd524529034518828c2)] ?_
  decide +kernel

theorem step169490 : Forces 14 118 15 [1,6,0,4,9,0,11,10,8,14,12,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step152371 : Forces 14 118 14 [1,6,0,4,9,0,11,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step169487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169488⟩, True.intro⟩, True.intro⟩, step169489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117457 : Forces 14 118 13 [1,6,0,4,9,0,11,10,8,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step152371
  decide +kernel

theorem step70789 : Forces 14 118 12 [1,6,0,4,9,0,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117454⟩, True.intro⟩, True.intro⟩, step117455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117456⟩, step117457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70790 : Forces 14 118 12 [1,6,0,4,9,0,0,10,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step70791 : Forces 14 118 12 [1,6,0,4,9,0,0,10,8,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a41344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step37587 : Forces 14 118 11 [1,6,0,4,9,0,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70787⟩, True.intro⟩, True.intro⟩, step70788⟩, step70789⟩, True.intro⟩, True.intro⟩, step70790⟩, step70791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37588 : Forces 14 118 11 [1,6,0,4,9,0,0,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step37589 : Forces 14 118 11 [1,6,0,4,9,0,0,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step20275 : Forces 14 118 10 [1,6,0,4,9,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37584⟩, True.intro⟩, True.intro⟩, step37585⟩, step37586⟩, step37587⟩, True.intro⟩, step37588⟩, step37589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37590 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37591 : Forces 14 118 11 [1,6,10,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step37592 : Forces 14 118 11 [1,6,0,4,10,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70792 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70793 : Forces 14 118 12 [1,6,11,4,0,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step70794 : Forces 14 118 12 [1,6,0,4,11,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step70795 : Forces 14 118 12 [1,6,0,4,0,9,10,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step70796 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step117458 : Forces 14 118 13 [1,6,0,4,0,9,10,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117459 : Forces 14 118 13 [1,6,12,4,0,9,10,0,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117460 : Forces 14 118 13 [1,6,0,4,12,9,10,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152372 : Forces 14 118 14 [1,6,0,4,0,9,10,12,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152373 : Forces 14 118 14 [1,6,13,4,0,9,10,12,8,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step152374 : Forces 14 118 14 [1,6,0,4,13,9,10,12,8,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step152375 : Forces 14 118 14 [1,6,0,4,0,9,10,12,8,13,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step117461 : Forces 14 118 13 [1,6,0,4,0,9,10,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152373⟩, True.intro⟩, step152374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117462 : Forces 14 118 13 [1,6,0,4,0,9,10,0,8,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70797 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117459⟩, True.intro⟩, step117460⟩, True.intro⟩, True.intro⟩, step117461⟩, True.intro⟩, step117462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37593 : Forces 14 118 11 [1,6,0,4,0,9,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70793⟩, True.intro⟩, step70794⟩, True.intro⟩, True.intro⟩, step70795⟩, True.intro⟩, step70796⟩, step70797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70798 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70799 : Forces 14 118 12 [1,6,11,4,0,9,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70800 : Forces 14 118 12 [1,6,0,4,11,9,0,10,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117463 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117464 : Forces 14 118 13 [1,6,12,4,0,9,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117465 : Forces 14 118 13 [1,6,0,4,12,9,11,10,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step117466 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step152376 : Forces 14 118 14 [1,6,0,4,0,9,11,10,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152377 : Forces 14 118 14 [1,6,13,4,0,9,11,10,8,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152378 : Forces 14 118 14 [1,6,0,4,13,9,11,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152379 : Forces 14 118 14 [1,6,0,4,0,9,11,10,8,13,12,3,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step117467 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step152376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152377⟩, True.intro⟩, step152378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70801 : Forces 14 118 12 [1,6,0,4,0,9,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step117463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117464⟩, True.intro⟩, step117465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117466⟩, step117467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117468 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117469 : Forces 14 118 13 [1,6,12,4,0,9,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117470 : Forces 14 118 13 [1,6,0,4,12,9,0,10,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152380 : Forces 14 118 14 [1,6,0,4,0,9,12,10,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152381 : Forces 14 118 14 [1,6,13,4,0,9,12,10,8,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152382 : Forces 14 118 14 [1,6,0,4,13,9,12,10,8,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step152383 : Forces 14 118 14 [1,6,0,4,0,9,12,10,8,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step117471 : Forces 14 118 13 [1,6,0,4,0,9,12,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step152380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152381⟩, True.intro⟩, step152382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117472 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,11,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70802 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step117468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117469⟩, True.intro⟩, step117470⟩, True.intro⟩, step117471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117473 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117474 : Forces 14 118 13 [1,6,12,4,0,9,0,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117475 : Forces 14 118 13 [1,6,0,4,12,9,0,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152384 : Forces 14 118 14 [1,6,0,4,0,9,12,10,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152385 : Forces 14 118 14 [1,6,13,4,0,9,12,10,8,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cb52452903462902946),(2,p 0x2d4a1a2948)] ?_
  decide +kernel

theorem step152386 : Forces 14 118 14 [1,6,0,4,13,9,12,10,8,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step152387 : Forces 14 118 14 [1,6,0,4,0,9,12,10,8,13,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117476 : Forces 14 118 13 [1,6,0,4,0,9,12,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step152384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152385⟩, True.intro⟩, step152386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117477 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70803 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117474⟩, True.intro⟩, step117475⟩, True.intro⟩, step117476⟩, True.intro⟩, True.intro⟩, step117477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37594 : Forces 14 118 11 [1,6,0,4,0,9,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70799⟩, True.intro⟩, step70800⟩, True.intro⟩, step70801⟩, True.intro⟩, True.intro⟩, step70802⟩, step70803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37595 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad255524e61e394834518828c2),(370,p 0x6cd5a86ad255524e61e39482c418820c2)] ?_
  decide +kernel

theorem step70804 : Forces 14 118 12 [1,6,0,4,0,9,0,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70805 : Forces 14 118 12 [1,6,11,4,0,9,0,0,8,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70806 : Forces 14 118 12 [1,6,0,4,11,9,0,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117478 : Forces 14 118 13 [1,6,0,4,0,9,11,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117479 : Forces 14 118 13 [1,6,12,4,0,9,11,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117480 : Forces 14 118 13 [1,6,0,4,12,9,11,0,8,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step117481 : Forces 14 118 13 [1,6,0,4,0,9,11,12,8,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step117482 : Forces 14 118 13 [1,6,0,4,0,9,11,0,8,12,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step70807 : Forces 14 118 12 [1,6,0,4,0,9,11,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117479⟩, True.intro⟩, step117480⟩, True.intro⟩, True.intro⟩, step117481⟩, True.intro⟩, step117482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117483 : Forces 14 118 13 [1,6,0,4,0,9,0,11,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117484 : Forces 14 118 13 [1,6,12,4,0,9,0,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step169491 : Forces 14 118 15 [1,6,0,4,12,9,0,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step169492 : Forces 14 118 15 [1,6,14,4,12,9,0,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step169493 : Forces 14 118 15 [1,6,0,4,12,9,14,11,8,0,10,3,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step169494 : Forces 14 118 15 [1,6,0,4,12,9,0,11,8,14,10,3,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730939439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step152388 : Forces 14 118 14 [1,6,0,4,12,9,0,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169493⟩, True.intro⟩, True.intro⟩, step169494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117485 : Forces 14 118 13 [1,6,0,4,12,9,0,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152388
  decide +kernel

theorem step169495 : Forces 14 118 15 [1,6,0,4,0,9,12,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169496 : Forces 14 118 15 [1,6,14,4,0,9,12,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step169497 : Forces 14 118 15 [1,6,0,4,14,9,12,11,8,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step169498 : Forces 14 118 15 [1,6,0,4,0,9,12,11,8,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step152389 : Forces 14 118 14 [1,6,0,4,0,9,12,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169496⟩, True.intro⟩, step169497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117486 : Forces 14 118 13 [1,6,0,4,0,9,12,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152389
  decide +kernel

theorem step117487 : Forces 14 118 13 [1,6,0,4,0,9,0,11,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70808 : Forces 14 118 12 [1,6,0,4,0,9,0,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step117483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117484⟩, True.intro⟩, step117485⟩, True.intro⟩, step117486⟩, True.intro⟩, True.intro⟩, step117487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70809 : Forces 14 118 12 [1,6,0,4,0,9,0,0,8,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37596 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step70804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70805⟩, True.intro⟩, step70806⟩, True.intro⟩, step70807⟩, step70808⟩, True.intro⟩, step70809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20276 : Forces 14 118 10 [1,6,0,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37591⟩, True.intro⟩, step37592⟩, True.intro⟩, step37593⟩, step37594⟩, True.intro⟩, step37595⟩, step37596⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
