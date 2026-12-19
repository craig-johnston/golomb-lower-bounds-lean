import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22383 : Forces 14 118 10 [3,1,0,6,0,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step22384 : Forces 14 118 10 [3,1,9,6,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step22385 : Forces 14 118 10 [3,1,0,6,9,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step42009 : Forces 14 118 11 [3,1,0,6,0,9,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step42010 : Forces 14 118 11 [3,1,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x36daea9273111ca40c51852882942),(2,p 0x6d555320e61e3148),(2,p 0x154d3447398314a)] ?_
  decide +kernel

theorem step42011 : Forces 14 118 11 [3,1,0,6,10,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x36dae992730839441c834618828c2),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step42012 : Forces 14 118 11 [3,1,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step80342 : Forces 14 118 12 [3,1,0,6,0,9,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80343 : Forces 14 118 12 [3,1,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80344 : Forces 14 118 12 [3,1,0,6,11,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step80345 : Forces 14 118 12 [3,1,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step128413 : Forces 14 118 13 [3,1,0,6,0,9,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128414 : Forces 14 118 13 [3,1,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128415 : Forces 14 118 13 [3,1,0,6,12,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step128416 : Forces 14 118 13 [3,1,0,6,0,9,12,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128417 : Forces 14 118 13 [3,1,0,6,0,9,0,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80346 : Forces 14 118 12 [3,1,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128414⟩, True.intro⟩, step128415⟩, True.intro⟩, step128416⟩, True.intro⟩, True.intro⟩, step128417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80347 : Forces 14 118 12 [3,1,0,6,0,9,0,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42013 : Forces 14 118 11 [3,1,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80343⟩, True.intro⟩, step80344⟩, True.intro⟩, step80345⟩, True.intro⟩, step80346⟩, step80347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42014 : Forces 14 118 11 [3,1,0,6,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366a9255324e61e39482c518828c2),(666,p 0x365a924d320e61e314824418820c2),(667,p 0x44739c294a)] ?_
  decide +kernel

theorem step42015 : Forces 14 118 11 [3,1,0,6,0,9,0,0,0,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b5d524e622394834518828c2),(1,p 0x1555320e61e314824418820c2)] ?_
  decide +kernel

theorem step22386 : Forces 14 118 10 [3,1,0,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42010⟩, True.intro⟩, step42011⟩, True.intro⟩, step42012⟩, step42013⟩, step42014⟩, step42015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42016 : Forces 14 118 11 [3,1,0,6,0,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42017 : Forces 14 118 11 [3,1,10,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x36dae520e4d11ca40c51852882942),(2,p 0x6d554941c89e3148),(2,p 0x154d321071e314a)] ?_
  decide +kernel

theorem step42018 : Forces 14 118 11 [3,1,0,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x36daa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step42019 : Forces 14 118 11 [3,1,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step80348 : Forces 14 118 12 [3,1,0,6,0,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step80349 : Forces 14 118 12 [3,1,11,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80350 : Forces 14 118 12 [3,1,0,6,11,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b6ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80351 : Forces 14 118 12 [3,1,0,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step128418 : Forces 14 118 13 [3,1,0,6,0,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128419 : Forces 14 118 13 [3,1,12,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172545 : Forces 14 118 15 [3,1,0,6,12,0,9,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172546 : Forces 14 118 15 [3,1,14,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184618 : Forces 14 118 17 [3,1,0,6,12,14,9,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184619 : Forces 14 118 17 [3,1,16,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step184620 : Forces 14 118 17 [3,1,0,6,12,14,9,10,11,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step180260 : Forces 14 118 16 [3,1,0,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172547 : Forces 14 118 15 [3,1,0,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180260
  decide +kernel

theorem step172548 : Forces 14 118 15 [3,1,0,6,12,0,9,10,11,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x446314318824418820c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step158498 : Forces 14 118 14 [3,1,0,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172546⟩, True.intro⟩, True.intro⟩, step172547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128420 : Forces 14 118 13 [3,1,0,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158498
  decide +kernel

theorem step128421 : Forces 14 118 13 [3,1,0,6,0,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128422 : Forces 14 118 13 [3,1,0,6,0,0,9,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step80352 : Forces 14 118 12 [3,1,0,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128419⟩, True.intro⟩, step128420⟩, step128421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80353 : Forces 14 118 12 [3,1,0,6,0,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42020 : Forces 14 118 11 [3,1,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80349⟩, True.intro⟩, step80350⟩, step80351⟩, True.intro⟩, True.intro⟩, step80352⟩, step80353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42021 : Forces 14 118 11 [3,1,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366a9254941c99e39482c518828c2),(666,p 0x365a924c941c89e314824418820c2),(667,p 0x21081a294a)] ?_
  decide +kernel

theorem step42022 : Forces 14 118 11 [3,1,0,6,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b5ca41c9a2394834518828c2),(1,p 0x1554941c89e314824418820c2)] ?_
  decide +kernel

theorem step22387 : Forces 14 118 10 [3,1,0,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42017⟩, True.intro⟩, step42018⟩, step42019⟩, True.intro⟩, step42020⟩, step42021⟩, step42022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42023 : Forces 14 118 11 [3,1,0,6,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step42024 : Forces 14 118 11 [3,1,10,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9694154d11ca40c51852882942),(2,p 0x6d529282689e3148),(2,p 0x154c94a089e314a)] ?_
  decide +kernel

theorem step42025 : Forces 14 118 11 [3,1,0,6,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x36b94941344731439882c518828c2),(2,p 0x1525291e318c)] ?_
  decide +kernel

theorem step80354 : Forces 14 118 12 [3,1,0,6,0,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80355 : Forces 14 118 12 [3,1,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step128423 : Forces 14 118 13 [3,1,0,6,11,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128424 : Forces 14 118 13 [3,1,12,6,11,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128425 : Forces 14 118 13 [3,1,0,6,11,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step128426 : Forces 14 118 13 [3,1,0,6,11,10,0,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step128427 : Forces 14 118 13 [3,1,0,6,11,10,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step80356 : Forces 14 118 12 [3,1,0,6,11,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step128423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128425⟩, True.intro⟩, step128426⟩, step128427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80357 : Forces 14 118 12 [3,1,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step128428 : Forces 14 118 13 [3,1,0,6,0,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128429 : Forces 14 118 13 [3,1,12,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172549 : Forces 14 118 15 [3,1,0,6,12,10,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172550 : Forces 14 118 15 [3,1,14,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184621 : Forces 14 118 17 [3,1,0,6,12,10,14,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184622 : Forces 14 118 17 [3,1,16,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184623 : Forces 14 118 17 [3,1,0,6,12,10,14,9,11,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step180261 : Forces 14 118 16 [3,1,0,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172551 : Forces 14 118 15 [3,1,0,6,12,10,14,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180261
  decide +kernel

theorem step172552 : Forces 14 118 15 [3,1,0,6,12,10,0,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step158499 : Forces 14 118 14 [3,1,0,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172551⟩, True.intro⟩, True.intro⟩, step172552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128430 : Forces 14 118 13 [3,1,0,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158499
  decide +kernel

theorem step128431 : Forces 14 118 13 [3,1,0,6,0,10,12,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9229481e314824418820c2),(834,p 0x1b29491a314824418820c2),(2500,p 0x294a)] ?_
  decide +kernel

theorem step128432 : Forces 14 118 13 [3,1,0,6,0,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step80358 : Forces 14 118 12 [3,1,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128429⟩, True.intro⟩, step128430⟩, True.intro⟩, step128431⟩, True.intro⟩, True.intro⟩, step128432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80359 : Forces 14 118 12 [3,1,0,6,0,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42026 : Forces 14 118 11 [3,1,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80355⟩, True.intro⟩, step80356⟩, True.intro⟩, step80357⟩, True.intro⟩, step80358⟩, step80359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80360 : Forces 14 118 12 [3,1,0,6,0,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step80361 : Forces 14 118 12 [3,1,11,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step128433 : Forces 14 118 13 [3,1,0,6,11,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128434 : Forces 14 118 13 [3,1,12,6,11,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128435 : Forces 14 118 13 [3,1,0,6,11,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step128436 : Forces 14 118 13 [3,1,0,6,11,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5245a904c831439882c518828c2),(588,p 0x6cb524529044731431882c518820c2),(1177,p 0x318c)] ?_
  decide +kernel

theorem step128437 : Forces 14 118 13 [3,1,0,6,11,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cb4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step80362 : Forces 14 118 12 [3,1,0,6,11,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step128433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128434⟩, True.intro⟩, True.intro⟩, step128435⟩, True.intro⟩, True.intro⟩, step128436⟩, step128437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80363 : Forces 14 118 12 [3,1,0,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step128438 : Forces 14 118 13 [3,1,0,6,0,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128439 : Forces 14 118 13 [3,1,12,6,0,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172553 : Forces 14 118 15 [3,1,0,6,12,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172554 : Forces 14 118 15 [3,1,14,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184624 : Forces 14 118 17 [3,1,0,6,12,14,10,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184625 : Forces 14 118 17 [3,1,16,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184626 : Forces 14 118 17 [3,1,0,6,12,14,10,9,11,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step180262 : Forces 14 118 16 [3,1,0,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172555 : Forces 14 118 15 [3,1,0,6,12,14,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180262
  decide +kernel

theorem step172556 : Forces 14 118 15 [3,1,0,6,12,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x446314318824418820c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step158500 : Forces 14 118 14 [3,1,0,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172554⟩, True.intro⟩, True.intro⟩, step172555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128440 : Forces 14 118 13 [3,1,0,6,12,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158500
  decide +kernel

theorem step128441 : Forces 14 118 13 [3,1,0,6,0,12,10,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9229481e314824418820c2),(834,p 0x1b29491a314824418820c2),(2500,p 0x294a)] ?_
  decide +kernel

theorem step128442 : Forces 14 118 13 [3,1,0,6,0,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step80364 : Forces 14 118 12 [3,1,0,6,0,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128439⟩, True.intro⟩, step128440⟩, step128441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80365 : Forces 14 118 12 [3,1,0,6,0,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42027 : Forces 14 118 11 [3,1,0,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80361⟩, True.intro⟩, step80362⟩, step80363⟩, True.intro⟩, True.intro⟩, step80364⟩, step80365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80366 : Forces 14 118 12 [3,1,0,6,0,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step80367 : Forces 14 118 12 [3,1,11,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80368 : Forces 14 118 12 [3,1,0,6,11,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a4134c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step128443 : Forces 14 118 13 [3,1,0,6,0,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128444 : Forces 14 118 13 [3,1,12,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128445 : Forces 14 118 13 [3,1,0,6,12,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0xd9aa48b520992730839439c82c518828c2),(588,p 0x6cb52452904c839839ca2c518820c2),(1177,p 0x39ce)] ?_
  decide +kernel

theorem step172557 : Forces 14 118 15 [3,1,0,6,0,11,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172558 : Forces 14 118 15 [3,1,14,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172559 : Forces 14 118 15 [3,1,0,6,14,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172560 : Forces 14 118 15 [3,1,0,6,0,11,12,9,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step158501 : Forces 14 118 14 [3,1,0,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172558⟩, True.intro⟩, step172559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128446 : Forces 14 118 13 [3,1,0,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158501
  decide +kernel

theorem step128447 : Forces 14 118 13 [3,1,0,6,0,11,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80369 : Forces 14 118 12 [3,1,0,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step128443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128444⟩, True.intro⟩, step128445⟩, True.intro⟩, step128446⟩, True.intro⟩, True.intro⟩, step128447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128448 : Forces 14 118 13 [3,1,0,6,0,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128449 : Forces 14 118 13 [3,1,12,6,0,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128450 : Forces 14 118 13 [3,1,0,6,12,0,11,9,10,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5245a904c831439882c518828c2),(588,p 0x6cb524529044731431882c518820c2),(1177,p 0x318c)] ?_
  decide +kernel

theorem step172561 : Forces 14 118 15 [3,1,0,6,0,12,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172562 : Forces 14 118 15 [3,1,14,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172563 : Forces 14 118 15 [3,1,0,6,14,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step172564 : Forces 14 118 15 [3,1,0,6,0,12,11,9,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step158502 : Forces 14 118 14 [3,1,0,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172562⟩, True.intro⟩, step172563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128451 : Forces 14 118 13 [3,1,0,6,0,12,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158502
  decide +kernel

theorem step128452 : Forces 14 118 13 [3,1,0,6,0,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80370 : Forces 14 118 12 [3,1,0,6,0,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step128448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128449⟩, True.intro⟩, step128450⟩, step128451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80371 : Forces 14 118 12 [3,1,0,6,0,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42028 : Forces 14 118 11 [3,1,0,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80367⟩, True.intro⟩, step80368⟩, step80369⟩, step80370⟩, True.intro⟩, True.intro⟩, step80371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42029 : Forces 14 118 11 [3,1,0,6,0,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b2d282a9a2394834518828c2),(1,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step22388 : Forces 14 118 10 [3,1,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42024⟩, True.intro⟩, step42025⟩, step42026⟩, step42027⟩, True.intro⟩, step42028⟩, step42029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42030 : Forces 14 118 11 [3,1,0,6,0,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step42031 : Forces 14 118 11 [3,1,10,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x366a925d54d11ca40c51852882942),(2,p 0x6ca524aa689e3148),(2,p 0x294a2689e314a)] ?_
  decide +kernel

theorem step42032 : Forces 14 118 11 [3,1,0,6,10,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 4999 [(345,p 0x366a925d54c8314398834518828c2),(172,p 0x365a9255344731439882c518828c2),(345,p 0x89e318c)] ?_
  decide +kernel

theorem step42033 : Forces 14 118 11 [3,1,0,6,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366a9255324e61e39482c518828c2),(666,p 0x365a924d320e61e314824418820c2),(667,p 0x44739c294a)] ?_
  decide +kernel

theorem step42034 : Forces 14 118 11 [3,1,0,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366a9254941c99e39482c518828c2),(666,p 0x365a924c941c89e314824418820c2),(667,p 0x21081a294a)] ?_
  decide +kernel

theorem step80372 : Forces 14 118 12 [3,1,0,6,0,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step80373 : Forces 14 118 12 [3,1,11,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80374 : Forces 14 118 12 [3,1,0,6,11,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a4134c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step128453 : Forces 14 118 13 [3,1,0,6,0,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128454 : Forces 14 118 13 [3,1,12,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128455 : Forces 14 118 13 [3,1,0,6,12,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0xd9aa48b520992730839439c82c518828c2),(588,p 0x6cb52452904c839839ca2c518820c2),(1177,p 0x39ce)] ?_
  decide +kernel

theorem step172565 : Forces 14 118 15 [3,1,0,6,0,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172566 : Forces 14 118 15 [3,1,14,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172567 : Forces 14 118 15 [3,1,0,6,14,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172568 : Forces 14 118 15 [3,1,0,6,0,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step158503 : Forces 14 118 14 [3,1,0,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172566⟩, True.intro⟩, step172567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128456 : Forces 14 118 13 [3,1,0,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158503
  decide +kernel

theorem step128457 : Forces 14 118 13 [3,1,0,6,0,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80375 : Forces 14 118 12 [3,1,0,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128454⟩, True.intro⟩, step128455⟩, True.intro⟩, step128456⟩, True.intro⟩, True.intro⟩, step128457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128458 : Forces 14 118 13 [3,1,0,6,0,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128459 : Forces 14 118 13 [3,1,12,6,0,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128460 : Forces 14 118 13 [3,1,0,6,12,0,11,10,9,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5245a904c831439882c518828c2),(588,p 0x6cb524529044731431882c518820c2),(1177,p 0x318c)] ?_
  decide +kernel

theorem step172569 : Forces 14 118 15 [3,1,0,6,0,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172570 : Forces 14 118 15 [3,1,14,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184627 : Forces 14 118 17 [3,1,0,6,14,12,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184628 : Forces 14 118 17 [3,1,16,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step184629 : Forces 14 118 17 [3,1,0,6,14,12,11,10,9,16,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step180263 : Forces 14 118 16 [3,1,0,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step184627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172571 : Forces 14 118 15 [3,1,0,6,14,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180263
  decide +kernel

theorem step172572 : Forces 14 118 15 [3,1,0,6,0,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step158504 : Forces 14 118 14 [3,1,0,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172570⟩, True.intro⟩, step172571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128461 : Forces 14 118 13 [3,1,0,6,0,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158504
  decide +kernel

theorem step128462 : Forces 14 118 13 [3,1,0,6,0,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step80376 : Forces 14 118 12 [3,1,0,6,0,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128459⟩, True.intro⟩, step128460⟩, step128461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80377 : Forces 14 118 12 [3,1,0,6,0,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42035 : Forces 14 118 11 [3,1,0,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step80372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80373⟩, True.intro⟩, step80374⟩, step80375⟩, step80376⟩, True.intro⟩, True.intro⟩, step80377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42036 : Forces 14 118 11 [3,1,0,6,0,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22389 : Forces 14 118 10 [3,1,0,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42031⟩, True.intro⟩, step42032⟩, step42033⟩, step42034⟩, step42035⟩, True.intro⟩, step42036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22390 : Forces 14 118 10 [3,1,0,6,0,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10001 [(175,p 0x36baa9a2414834518828c2),(351,p 0x36baa9a2394834518828c2),(176,p 0x36aa699e39482c518828c2),(351,p 0x2aaa689e314824418820c2),(175,p 0x2a9a689a314824418820c2),(176,p 0x2689e318c),(175,p 0x4210)] ?_
  decide +kernel

theorem step12121 : Forces 14 118 9 [3,1,0,6,0,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22384⟩, True.intro⟩, step22385⟩, step22386⟩, step22387⟩, step22388⟩, step22389⟩, step22390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12122 : Forces 14 118 9 [3,1,0,0,6,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step12123 : Forces 14 118 9 [3,1,8,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1b6d955344831468a41852082902),(371,p 0x1b6d555344831468a41852082902),(370,p 0x1b6d555344731468a41852082902),(2593,p 0x2eaa689e318c)] ?_
  decide +kernel

theorem step12124 : Forces 14 118 9 [3,1,0,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(305,p 0x1b6db5d54c8314418834618828c2),(458,p 0x1b6db5d54c8314398834518828c2),(229,p 0x1b6d755344731439882c518828c2),(153,p 0x356b2689e318c),(305,p 0x2d6b2239ce)] ?_
  decide +kernel

end Pure14L118
