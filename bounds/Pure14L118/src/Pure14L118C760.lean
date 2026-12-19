import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37534 : Forces 14 118 11 [1,6,0,4,0,0,8,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37535 : Forces 14 118 11 [1,6,10,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37536 : Forces 14 118 11 [1,6,0,4,10,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step70636 : Forces 14 118 12 [1,6,0,4,0,10,8,0,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70637 : Forces 14 118 12 [1,6,11,4,0,10,8,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70638 : Forces 14 118 12 [1,6,0,4,11,10,8,0,0,0,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x6d54c941c420c2c418820c2),(2857,p 0x264210)] ?_
  decide +kernel

theorem step70639 : Forces 14 118 12 [1,6,0,4,0,10,8,11,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152232 : Forces 14 118 14 [1,6,0,4,0,10,8,0,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step152233 : Forces 14 118 14 [1,6,13,4,0,10,8,0,11,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x36529254941c420c3c62902946),(1,p 0x1b294926420e21061e3148)] ?_
  decide +kernel

theorem step152234 : Forces 14 118 14 [1,6,0,4,13,10,8,0,11,0,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x3662924c941c420c2c418820c2),(2857,p 0x4210)] ?_
  decide +kernel

theorem step178464 : Forces 14 118 16 [1,6,0,4,0,10,8,13,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178465 : Forces 14 118 16 [1,6,15,4,0,10,8,13,11,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step183762 : Forces 14 118 17 [1,6,0,4,15,10,8,13,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183763 : Forces 14 118 17 [1,6,16,4,15,10,8,13,11,0,9,3,2] [] Required := by
  refine collision 0 5 5 9 42 ?_
  decide +kernel

theorem step183764 : Forces 14 118 17 [1,6,0,4,15,10,8,13,11,16,9,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step178466 : Forces 14 118 16 [1,6,0,4,15,10,8,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step183762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178467 : Forces 14 118 16 [1,6,0,4,0,10,8,13,11,15,9,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step169429 : Forces 14 118 15 [1,6,0,4,0,10,8,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178465⟩, True.intro⟩, step178466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152235 : Forces 14 118 14 [1,6,0,4,0,10,8,13,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169429
  decide +kernel

theorem step152236 : Forces 14 118 14 [1,6,0,4,0,10,8,0,11,13,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step117223 : Forces 14 118 13 [1,6,0,4,0,10,8,0,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152233⟩, True.intro⟩, step152234⟩, True.intro⟩, True.intro⟩, step152235⟩, True.intro⟩, step152236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70640 : Forces 14 118 12 [1,6,0,4,0,10,8,0,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117223
  decide +kernel

theorem step70641 : Forces 14 118 12 [1,6,0,4,0,10,8,0,0,11,9,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37537 : Forces 14 118 11 [1,6,0,4,0,10,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70637⟩, True.intro⟩, step70638⟩, True.intro⟩, True.intro⟩, step70639⟩, step70640⟩, step70641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70642 : Forces 14 118 12 [1,6,0,4,0,0,8,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70643 : Forces 14 118 12 [1,6,11,4,0,0,8,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70644 : Forces 14 118 12 [1,6,0,4,11,0,8,10,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step70645 : Forces 14 118 12 [1,6,0,4,0,11,8,10,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step152237 : Forces 14 118 14 [1,6,0,4,0,0,8,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152238 : Forces 14 118 14 [1,6,13,4,0,0,8,10,11,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xa5287962948)] ?_
  decide +kernel

theorem step178468 : Forces 14 118 16 [1,6,0,4,13,0,8,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178469 : Forces 14 118 16 [1,6,15,4,13,0,8,10,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step183765 : Forces 14 118 17 [1,6,0,4,13,15,8,10,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183766 : Forces 14 118 17 [1,6,16,4,13,15,8,10,11,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step183767 : Forces 14 118 17 [1,6,0,4,13,15,8,10,11,16,9,3,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step178470 : Forces 14 118 16 [1,6,0,4,13,15,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step183765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178471 : Forces 14 118 16 [1,6,0,4,13,0,8,10,11,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169430 : Forces 14 118 15 [1,6,0,4,13,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178469⟩, True.intro⟩, True.intro⟩, step178470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152239 : Forces 14 118 14 [1,6,0,4,13,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169430
  decide +kernel

theorem step152240 : Forces 14 118 14 [1,6,0,4,0,13,8,10,11,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152241 : Forces 14 118 14 [1,6,0,4,0,0,8,10,11,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x9a2414834518828c2),(416,p 0x99e39482c418820c2),(417,p 0x89a31482c418820c2)] ?_
  decide +kernel

theorem step117224 : Forces 14 118 13 [1,6,0,4,0,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152238⟩, True.intro⟩, step152239⟩, step152240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70646 : Forces 14 118 12 [1,6,0,4,0,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117224
  decide +kernel

theorem step70647 : Forces 14 118 12 [1,6,0,4,0,0,8,10,0,11,9,3,2] [] Required := by
  refine priced 7 [(1,p 0xc94940949c89e39482c418820c2)] ?_
  decide +kernel

theorem step37538 : Forces 14 118 11 [1,6,0,4,0,0,8,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70643⟩, True.intro⟩, step70644⟩, step70645⟩, True.intro⟩, True.intro⟩, step70646⟩, step70647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70648 : Forces 14 118 12 [1,6,0,4,0,0,8,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step70649 : Forces 14 118 12 [1,6,11,4,0,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step70650 : Forces 14 118 12 [1,6,0,4,11,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step152242 : Forces 14 118 14 [1,6,0,4,0,11,8,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step152243 : Forces 14 118 14 [1,6,13,4,0,11,8,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step152244 : Forces 14 118 14 [1,6,0,4,13,11,8,0,10,0,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x3662924c941c420c2c418820c2),(2857,p 0x4210)] ?_
  decide +kernel

theorem step178472 : Forces 14 118 16 [1,6,0,4,0,11,8,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178473 : Forces 14 118 16 [1,6,15,4,0,11,8,13,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178474 : Forces 14 118 16 [1,6,0,4,15,11,8,13,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step178475 : Forces 14 118 16 [1,6,0,4,0,11,8,13,10,15,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step169431 : Forces 14 118 15 [1,6,0,4,0,11,8,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178473⟩, True.intro⟩, step178474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152245 : Forces 14 118 14 [1,6,0,4,0,11,8,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169431
  decide +kernel

theorem step152246 : Forces 14 118 14 [1,6,0,4,0,11,8,0,10,13,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step117225 : Forces 14 118 13 [1,6,0,4,0,11,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152243⟩, True.intro⟩, step152244⟩, True.intro⟩, True.intro⟩, step152245⟩, True.intro⟩, step152246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70651 : Forces 14 118 12 [1,6,0,4,0,11,8,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117225
  decide +kernel

theorem step152247 : Forces 14 118 14 [1,6,0,4,0,0,8,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152248 : Forces 14 118 14 [1,6,13,4,0,0,8,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step178476 : Forces 14 118 16 [1,6,0,4,13,0,8,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178477 : Forces 14 118 16 [1,6,15,4,13,0,8,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step183768 : Forces 14 118 17 [1,6,0,4,13,15,8,11,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183769 : Forces 14 118 17 [1,6,16,4,13,15,8,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step183770 : Forces 14 118 17 [1,6,0,4,13,15,8,11,10,16,9,3,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step178478 : Forces 14 118 16 [1,6,0,4,13,15,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step183768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178479 : Forces 14 118 16 [1,6,0,4,13,0,8,11,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169432 : Forces 14 118 15 [1,6,0,4,13,0,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178477⟩, True.intro⟩, True.intro⟩, step178478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152249 : Forces 14 118 14 [1,6,0,4,13,0,8,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169432
  decide +kernel

theorem step152250 : Forces 14 118 14 [1,6,0,4,0,13,8,11,10,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152251 : Forces 14 118 14 [1,6,0,4,0,0,8,11,10,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x9a2414834518828c2),(416,p 0x99e39482c418820c2),(417,p 0x89a31482c418820c2)] ?_
  decide +kernel

theorem step117226 : Forces 14 118 13 [1,6,0,4,0,0,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152248⟩, True.intro⟩, step152249⟩, step152250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70652 : Forces 14 118 12 [1,6,0,4,0,0,8,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117226
  decide +kernel

theorem step70653 : Forces 14 118 12 [1,6,0,4,0,0,8,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step37539 : Forces 14 118 11 [1,6,0,4,0,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step70648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70649⟩, True.intro⟩, step70650⟩, step70651⟩, True.intro⟩, step70652⟩, True.intro⟩, step70653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37540 : Forces 14 118 11 [1,6,0,4,0,0,8,0,0,10,9,3,2] [] Required := by
  refine priced 10000 [(1042,p 0x1b54941c89e39482c418820c2),(208,p 0x1554941c89e31482c418820c2),(208,p 0x154c841c79a314824418820c2),(625,p 0x21081a294a)] ?_
  decide +kernel

theorem step20264 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37535⟩, True.intro⟩, step37536⟩, step37537⟩, True.intro⟩, step37538⟩, step37539⟩, step37540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20265 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step20266 : Forces 14 118 10 [1,6,9,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 5002 [(139,p 0xdb6a9494154d120a40e51862883142),(139,p 0x1b6d529282689e3148),(1111,p 0x1b5552528226962948)] ?_
  decide +kernel

theorem step37541 : Forces 14 118 11 [1,6,0,4,9,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step37542 : Forces 14 118 11 [1,6,10,4,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step37543 : Forces 14 118 11 [1,6,0,4,9,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step70654 : Forces 14 118 12 [1,6,0,4,9,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70655 : Forces 14 118 12 [1,6,11,4,9,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70656 : Forces 14 118 12 [1,6,0,4,9,11,10,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step117227 : Forces 14 118 13 [1,6,0,4,9,0,10,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117228 : Forces 14 118 13 [1,6,12,4,9,0,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step117229 : Forces 14 118 13 [1,6,0,4,9,12,10,8,11,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48b520528e34518828c2),(1,p 0x1b6cb524529034518828c2)] ?_
  decide +kernel

theorem step117230 : Forces 14 118 13 [1,6,0,4,9,0,10,8,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step169433 : Forces 14 118 15 [1,6,0,4,9,0,10,8,11,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169434 : Forces 14 118 15 [1,6,14,4,9,0,10,8,11,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169435 : Forces 14 118 15 [1,6,0,4,9,14,10,8,11,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9aa48b520528e34518828c2),(333,p 0x6cc524529034518828c2)] ?_
  decide +kernel

theorem step169436 : Forces 14 118 15 [1,6,0,4,9,0,10,8,11,14,12,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step152252 : Forces 14 118 14 [1,6,0,4,9,0,10,8,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step169433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169434⟩, True.intro⟩, True.intro⟩, step169435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117231 : Forces 14 118 13 [1,6,0,4,9,0,10,8,11,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step152252
  decide +kernel

theorem step70657 : Forces 14 118 12 [1,6,0,4,9,0,10,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117228⟩, True.intro⟩, True.intro⟩, step117229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117230⟩, step117231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70658 : Forces 14 118 12 [1,6,0,4,9,0,10,8,0,11,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad454a4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117232 : Forces 14 118 13 [1,6,0,4,9,0,10,8,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step117233 : Forces 14 118 13 [1,6,12,4,9,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117234 : Forces 14 118 13 [1,6,0,4,9,12,10,8,0,0,11,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5494a04a4e2c418820c2),(2857,p 0x2a4a52)] ?_
  decide +kernel

theorem step178480 : Forces 14 118 16 [1,6,0,4,9,0,10,8,12,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178481 : Forces 14 118 16 [1,6,15,4,9,0,10,8,12,0,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x3662924473143988)] ?_
  decide +kernel

theorem step185842 : Forces 14 118 18 [1,6,0,4,9,15,10,8,12,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185843 : Forces 14 118 18 [1,6,17,4,9,15,10,8,12,0,11,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step185844 : Forces 14 118 18 [1,6,0,4,9,15,10,8,12,17,11,3,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step183771 : Forces 14 118 17 [1,6,0,4,9,15,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step185842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178482 : Forces 14 118 16 [1,6,0,4,9,15,10,8,12,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step183771
  decide +kernel

theorem step178483 : Forces 14 118 16 [1,6,0,4,9,0,10,8,12,15,11,3,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step169437 : Forces 14 118 15 [1,6,0,4,9,0,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step178480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178481⟩, True.intro⟩, True.intro⟩, step178482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152253 : Forces 14 118 14 [1,6,0,4,9,0,10,8,12,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169437
  decide +kernel

theorem step117235 : Forces 14 118 13 [1,6,0,4,9,0,10,8,12,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step152253
  decide +kernel

theorem step117236 : Forces 14 118 13 [1,6,0,4,9,0,10,8,0,12,11,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cb4a0524e4c8314418834518828c2),(263,p 0x6cb4a0524e44831439882c518828c2),(264,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step70659 : Forces 14 118 12 [1,6,0,4,9,0,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117233⟩, True.intro⟩, True.intro⟩, step117234⟩, True.intro⟩, True.intro⟩, step117235⟩, step117236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37544 : Forces 14 118 11 [1,6,0,4,9,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70655⟩, True.intro⟩, True.intro⟩, step70656⟩, True.intro⟩, True.intro⟩, step70657⟩, step70658⟩, step70659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70660 : Forces 14 118 12 [1,6,0,4,9,0,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step70661 : Forces 14 118 12 [1,6,11,4,9,0,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70662 : Forces 14 118 12 [1,6,0,4,9,11,0,8,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117237 : Forces 14 118 13 [1,6,0,4,9,0,11,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117238 : Forces 14 118 13 [1,6,12,4,9,0,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step117239 : Forces 14 118 13 [1,6,0,4,9,12,11,8,10,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48b520528e34518828c2),(1,p 0x1b6cb524529034518828c2)] ?_
  decide +kernel

theorem step117240 : Forces 14 118 13 [1,6,0,4,9,0,11,8,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step169438 : Forces 14 118 15 [1,6,0,4,9,0,11,8,10,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169439 : Forces 14 118 15 [1,6,14,4,9,0,11,8,10,0,12,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step183772 : Forces 14 118 17 [1,6,0,4,9,14,11,8,10,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183773 : Forces 14 118 17 [1,6,16,4,9,14,11,8,10,0,12,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step183774 : Forces 14 118 17 [1,6,0,4,9,14,11,8,10,16,12,3,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step178484 : Forces 14 118 16 [1,6,0,4,9,14,11,8,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step183772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169440 : Forces 14 118 15 [1,6,0,4,9,14,11,8,10,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step178484
  decide +kernel

theorem step169441 : Forces 14 118 15 [1,6,0,4,9,0,11,8,10,14,12,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step152254 : Forces 14 118 14 [1,6,0,4,9,0,11,8,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step169438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169439⟩, True.intro⟩, True.intro⟩, step169440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117241 : Forces 14 118 13 [1,6,0,4,9,0,11,8,10,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step152254
  decide +kernel

theorem step70663 : Forces 14 118 12 [1,6,0,4,9,0,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117238⟩, True.intro⟩, True.intro⟩, step117239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117240⟩, step117241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70664 : Forces 14 118 12 [1,6,0,4,9,0,0,8,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step117242 : Forces 14 118 13 [1,6,0,4,9,0,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step117243 : Forces 14 118 13 [1,6,12,4,9,0,0,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117244 : Forces 14 118 13 [1,6,0,4,9,12,0,8,10,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step178485 : Forces 14 118 16 [1,6,0,4,9,0,12,8,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178486 : Forces 14 118 16 [1,6,15,4,9,0,12,8,10,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x294a1e318a),(2,p 0xa528318c)] ?_
  decide +kernel

theorem step185845 : Forces 14 118 18 [1,6,0,4,9,15,12,8,10,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185846 : Forces 14 118 18 [1,6,17,4,9,15,12,8,10,0,11,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step185847 : Forces 14 118 18 [1,6,0,4,9,15,12,8,10,17,11,3,2] [] Required := by
  refine collision 3 6 9 11 28 ?_
  decide +kernel

theorem step183775 : Forces 14 118 17 [1,6,0,4,9,15,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step185845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178487 : Forces 14 118 16 [1,6,0,4,9,15,12,8,10,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step183775
  decide +kernel

theorem step178488 : Forces 14 118 16 [1,6,0,4,9,0,12,8,10,15,11,3,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step169442 : Forces 14 118 15 [1,6,0,4,9,0,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step178485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178486⟩, True.intro⟩, True.intro⟩, step178487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152255 : Forces 14 118 14 [1,6,0,4,9,0,12,8,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169442
  decide +kernel

theorem step117245 : Forces 14 118 13 [1,6,0,4,9,0,12,8,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step152255
  decide +kernel

theorem step117246 : Forces 14 118 13 [1,6,0,4,9,0,0,8,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step70665 : Forces 14 118 12 [1,6,0,4,9,0,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117243⟩, True.intro⟩, True.intro⟩, step117244⟩, step117245⟩, True.intro⟩, True.intro⟩, step117246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37545 : Forces 14 118 11 [1,6,0,4,9,0,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70661⟩, True.intro⟩, True.intro⟩, step70662⟩, step70663⟩, True.intro⟩, True.intro⟩, step70664⟩, step70665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37546 : Forces 14 118 11 [1,6,0,4,9,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step37547 : Forces 14 118 11 [1,6,0,4,9,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step20267 : Forces 14 118 10 [1,6,0,4,9,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37542⟩, True.intro⟩, True.intro⟩, step37543⟩, step37544⟩, True.intro⟩, step37545⟩, step37546⟩, step37547⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
