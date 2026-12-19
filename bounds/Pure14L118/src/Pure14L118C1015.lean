import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42604 : Forces 14 118 11 [3,1,0,8,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step42605 : Forces 14 118 11 [3,1,10,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step42606 : Forces 14 118 11 [3,1,0,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81398 : Forces 14 118 12 [3,1,0,8,9,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81399 : Forces 14 118 12 [3,1,11,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step81400 : Forces 14 118 12 [3,1,0,8,9,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(139,p 0xdb6d96940a49c4a4c34618830c2),(694,p 0xdb6d96940a49c4a4c34518828c2),(139,p 0xdb6a94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step81401 : Forces 14 118 12 [3,1,0,8,9,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step81402 : Forces 14 118 12 [3,1,0,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x366ad46cb4a0524e4c831441882c518828c2),(208,p 0x366ad45ca4a04a4e44831439882c518828c2),(104,p 0x366ad45ca4a04a4e44831439882c518820c2),(209,p 0x366ad45ca4a04a4e44731431882c518820c2)] ?_
  decide +kernel

theorem step81403 : Forces 14 118 12 [3,1,0,8,9,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42607 : Forces 14 118 11 [3,1,0,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81399⟩, True.intro⟩, True.intro⟩, step81400⟩, True.intro⟩, True.intro⟩, step81401⟩, step81402⟩, step81403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81404 : Forces 14 118 12 [3,1,0,8,9,0,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81405 : Forces 14 118 12 [3,1,11,8,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step81406 : Forces 14 118 12 [3,1,0,8,9,11,0,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step81407 : Forces 14 118 12 [3,1,0,8,9,0,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step81408 : Forces 14 118 12 [3,1,0,8,9,0,0,6,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step81409 : Forces 14 118 12 [3,1,0,8,9,0,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42608 : Forces 14 118 11 [3,1,0,8,9,0,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81405⟩, True.intro⟩, True.intro⟩, step81406⟩, step81407⟩, True.intro⟩, True.intro⟩, step81408⟩, step81409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42609 : Forces 14 118 11 [3,1,0,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(301,p 0x6cd5a8d9a94154c8314418834618828c2),(181,p 0x6cd5a8d9694154c831441882c518828c2),(120,p 0x6cd5a8d96941544831439882c518828c2),(121,p 0x6cd5a8b94941344831439882c518828c2),(241,p 0x6cd5a8b94941344831439882c518820c2),(120,p 0x6cd5a8b94941344731431882c518820c2)] ?_
  decide +kernel

theorem step42610 : Forces 14 118 11 [3,1,0,8,9,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step22553 : Forces 14 118 10 [3,1,0,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42605⟩, True.intro⟩, True.intro⟩, step42606⟩, step42607⟩, True.intro⟩, step42608⟩, step42609⟩, step42610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42611 : Forces 14 118 11 [3,1,0,8,0,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step42612 : Forces 14 118 11 [3,1,10,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148),(667,p 0x5494a4294a)] ?_
  decide +kernel

theorem step42613 : Forces 14 118 11 [3,1,0,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81410 : Forces 14 118 12 [3,1,0,8,0,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step81411 : Forces 14 118 12 [3,1,11,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step81412 : Forces 14 118 12 [3,1,0,8,11,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step129519 : Forces 14 118 13 [3,1,0,8,0,9,10,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129520 : Forces 14 118 13 [3,1,12,8,0,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129521 : Forces 14 118 13 [3,1,0,8,12,9,10,6,11,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129522 : Forces 14 118 13 [3,1,0,8,0,9,10,6,11,12,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129523 : Forces 14 118 13 [3,1,0,8,0,9,10,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81413 : Forces 14 118 12 [3,1,0,8,0,9,10,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129520⟩, True.intro⟩, step129521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129522⟩, step129523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81414 : Forces 14 118 12 [3,1,0,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step81415 : Forces 14 118 12 [3,1,0,8,0,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42614 : Forces 14 118 11 [3,1,0,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81411⟩, True.intro⟩, step81412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81413⟩, step81414⟩, step81415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81416 : Forces 14 118 12 [3,1,0,8,0,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81417 : Forces 14 118 12 [3,1,11,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81418 : Forces 14 118 12 [3,1,0,8,11,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129524 : Forces 14 118 13 [3,1,0,8,0,9,11,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129525 : Forces 14 118 13 [3,1,12,8,0,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129526 : Forces 14 118 13 [3,1,0,8,12,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129527 : Forces 14 118 13 [3,1,0,8,0,9,11,6,10,12,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab50d5a46ad02d6726414834618830c2),(833,p 0x1b356a1e314824418820c2),(120,p 0x356b1a314824418820c2)] ?_
  decide +kernel

theorem step129528 : Forces 14 118 13 [3,1,0,8,0,9,11,6,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81419 : Forces 14 118 12 [3,1,0,8,0,9,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129525⟩, True.intro⟩, step129526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129527⟩, step129528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81420 : Forces 14 118 12 [3,1,0,8,0,9,0,6,10,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step81421 : Forces 14 118 12 [3,1,0,8,0,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42615 : Forces 14 118 11 [3,1,0,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81417⟩, True.intro⟩, step81418⟩, True.intro⟩, step81419⟩, True.intro⟩, True.intro⟩, step81420⟩, step81421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42616 : Forces 14 118 11 [3,1,0,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step81422 : Forces 14 118 12 [3,1,0,8,0,9,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81423 : Forces 14 118 12 [3,1,11,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129529 : Forces 14 118 13 [3,1,0,8,11,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129530 : Forces 14 118 13 [3,1,12,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step158902 : Forces 14 118 14 [3,1,0,8,11,9,12,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158903 : Forces 14 118 14 [3,1,13,8,11,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158904 : Forces 14 118 14 [3,1,0,8,11,9,12,6,13,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158905 : Forces 14 118 14 [3,1,0,8,11,9,12,6,0,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step129531 : Forces 14 118 13 [3,1,0,8,11,9,12,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step158902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158904⟩, step158905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129532 : Forces 14 118 13 [3,1,0,8,11,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step129533 : Forces 14 118 13 [3,1,0,8,11,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd4a0a92730839441c834618830c2),(555,p 0x2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81424 : Forces 14 118 12 [3,1,0,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129531⟩, True.intro⟩, step129532⟩, step129533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81425 : Forces 14 118 12 [3,1,0,8,0,9,11,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81426 : Forces 14 118 12 [3,1,0,8,0,9,0,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81427 : Forces 14 118 12 [3,1,0,8,0,9,0,6,0,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step42617 : Forces 14 118 11 [3,1,0,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81423⟩, True.intro⟩, step81424⟩, True.intro⟩, step81425⟩, True.intro⟩, step81426⟩, step81427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22554 : Forces 14 118 10 [3,1,0,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42612⟩, True.intro⟩, step42613⟩, True.intro⟩, step42614⟩, True.intro⟩, step42615⟩, step42616⟩, step42617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42618 : Forces 14 118 11 [3,1,0,8,0,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step42619 : Forces 14 118 11 [3,1,10,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6d54c94a079a2948),(1,p 0x1755325281a294a)] ?_
  decide +kernel

theorem step81428 : Forces 14 118 12 [3,1,0,8,10,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81429 : Forces 14 118 12 [3,1,11,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81430 : Forces 14 118 12 [3,1,0,8,10,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xdb6d96940a49c4a4c34518828c2),(257,p 0xdb6a94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step129534 : Forces 14 118 13 [3,1,0,8,10,0,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129535 : Forces 14 118 13 [3,1,12,8,10,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step129536 : Forces 14 118 13 [3,1,0,8,10,12,9,6,11,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129537 : Forces 14 118 13 [3,1,0,8,10,0,9,6,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129538 : Forces 14 118 13 [3,1,0,8,10,0,9,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step81431 : Forces 14 118 12 [3,1,0,8,10,0,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129535⟩, True.intro⟩, True.intro⟩, step129536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129537⟩, step129538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81432 : Forces 14 118 12 [3,1,0,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x366ad46cb4a0524e4c831441882c518828c2),(208,p 0x366ad45ca4a04a4e44831439882c518828c2),(104,p 0x366ad45ca4a04a4e44831439882c518820c2),(209,p 0x366ad45ca4a04a4e44731431882c518820c2)] ?_
  decide +kernel

theorem step81433 : Forces 14 118 12 [3,1,0,8,10,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step42620 : Forces 14 118 11 [3,1,0,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81429⟩, True.intro⟩, True.intro⟩, step81430⟩, True.intro⟩, True.intro⟩, step81431⟩, step81432⟩, step81433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81434 : Forces 14 118 12 [3,1,0,8,0,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step81435 : Forces 14 118 12 [3,1,11,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81436 : Forces 14 118 12 [3,1,0,8,11,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step129539 : Forces 14 118 13 [3,1,0,8,0,10,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129540 : Forces 14 118 13 [3,1,12,8,0,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x1b6cd5246a90294714a31320a40c51862883142),(476,p 0xdb66a92354814a3911ca40c51852882942),(794,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step129541 : Forces 14 118 13 [3,1,0,8,12,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129542 : Forces 14 118 13 [3,1,0,8,0,10,9,6,11,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129543 : Forces 14 118 13 [3,1,0,8,0,10,9,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81437 : Forces 14 118 12 [3,1,0,8,0,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129540⟩, True.intro⟩, step129541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129542⟩, step129543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81438 : Forces 14 118 12 [3,1,0,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step129544 : Forces 14 118 13 [3,1,0,8,0,10,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129545 : Forces 14 118 13 [3,1,12,8,0,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158906 : Forces 14 118 14 [3,1,0,8,12,10,9,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158907 : Forces 14 118 14 [3,1,13,8,12,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step158908 : Forces 14 118 14 [3,1,0,8,12,10,9,6,13,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158909 : Forces 14 118 14 [3,1,0,8,12,10,9,6,0,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step129546 : Forces 14 118 13 [3,1,0,8,12,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step158906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158908⟩, step158909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129547 : Forces 14 118 13 [3,1,0,8,0,10,9,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step129548 : Forces 14 118 13 [3,1,0,8,0,10,9,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step81439 : Forces 14 118 12 [3,1,0,8,0,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step129544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129545⟩, True.intro⟩, step129546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129547⟩, step129548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42621 : Forces 14 118 11 [3,1,0,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81435⟩, True.intro⟩, step81436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81437⟩, step81438⟩, step81439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81440 : Forces 14 118 12 [3,1,0,8,0,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81441 : Forces 14 118 12 [3,1,11,8,0,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step129549 : Forces 14 118 13 [3,1,0,8,11,0,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129550 : Forces 14 118 13 [3,1,12,8,11,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129551 : Forces 14 118 13 [3,1,0,8,11,12,9,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x36d9aa48b520528e34518828c2),(257,p 0x1b6ca52452902c518828c2)] ?_
  decide +kernel

theorem step129552 : Forces 14 118 13 [3,1,0,8,11,0,9,6,10,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129553 : Forces 14 118 13 [3,1,0,8,11,0,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81442 : Forces 14 118 12 [3,1,0,8,11,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129550⟩, True.intro⟩, True.intro⟩, step129551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129552⟩, step129553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129554 : Forces 14 118 13 [3,1,0,8,0,11,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129555 : Forces 14 118 13 [3,1,12,8,0,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129556 : Forces 14 118 13 [3,1,0,8,12,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129557 : Forces 14 118 13 [3,1,0,8,0,11,9,6,10,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step158910 : Forces 14 118 14 [3,1,0,8,0,11,9,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158911 : Forces 14 118 14 [3,1,13,8,0,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step172787 : Forces 14 118 15 [3,1,0,8,13,11,9,6,10,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172788 : Forces 14 118 15 [3,1,14,8,13,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step172789 : Forces 14 118 15 [3,1,0,8,13,11,9,6,10,14,12,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step158912 : Forces 14 118 14 [3,1,0,8,13,11,9,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step172787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158913 : Forces 14 118 14 [3,1,0,8,0,11,9,6,10,13,12,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step129558 : Forces 14 118 13 [3,1,0,8,0,11,9,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step158910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158911⟩, True.intro⟩, step158912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81443 : Forces 14 118 12 [3,1,0,8,0,11,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129555⟩, True.intro⟩, step129556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129557⟩, step129558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81444 : Forces 14 118 12 [3,1,0,8,0,0,9,6,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81445 : Forces 14 118 12 [3,1,0,8,0,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42622 : Forces 14 118 11 [3,1,0,8,0,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81441⟩, True.intro⟩, step81442⟩, step81443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81444⟩, step81445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42623 : Forces 14 118 11 [3,1,0,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step42624 : Forces 14 118 11 [3,1,0,8,0,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22555 : Forces 14 118 10 [3,1,0,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42619⟩, True.intro⟩, step42620⟩, step42621⟩, True.intro⟩, True.intro⟩, step42622⟩, step42623⟩, step42624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42625 : Forces 14 118 11 [3,1,0,8,0,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step42626 : Forces 14 118 11 [3,1,10,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x6db2d4914a41544d18a40a51852882942),(434,p 0xdaa529229482679a2948),(435,p 0xdaa52922948267962948),(435,p 0x6ca52889e294a)] ?_
  decide +kernel

theorem step81446 : Forces 14 118 12 [3,1,0,8,10,0,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81447 : Forces 14 118 12 [3,1,11,8,10,0,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81448 : Forces 14 118 12 [3,1,0,8,10,11,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129559 : Forces 14 118 13 [3,1,0,8,10,0,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129560 : Forces 14 118 13 [3,1,12,8,10,0,11,6,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step129561 : Forces 14 118 13 [3,1,0,8,10,12,11,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x36d9aa48b520528e34518828c2),(257,p 0x1b6ca52452902c518828c2)] ?_
  decide +kernel

theorem step129562 : Forces 14 118 13 [3,1,0,8,10,0,11,6,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129563 : Forces 14 118 13 [3,1,0,8,10,0,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81449 : Forces 14 118 12 [3,1,0,8,10,0,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129560⟩, True.intro⟩, True.intro⟩, step129561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129562⟩, step129563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81450 : Forces 14 118 12 [3,1,0,8,10,0,0,6,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step81451 : Forces 14 118 12 [3,1,0,8,10,0,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step42627 : Forces 14 118 11 [3,1,0,8,10,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81447⟩, True.intro⟩, True.intro⟩, step81448⟩, step81449⟩, True.intro⟩, True.intro⟩, step81450⟩, step81451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81452 : Forces 14 118 12 [3,1,0,8,0,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81453 : Forces 14 118 12 [3,1,11,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81454 : Forces 14 118 12 [3,1,0,8,11,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129564 : Forces 14 118 13 [3,1,0,8,0,10,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129565 : Forces 14 118 13 [3,1,12,8,0,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step129566 : Forces 14 118 13 [3,1,0,8,12,10,11,6,9,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129567 : Forces 14 118 13 [3,1,0,8,0,10,11,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129568 : Forces 14 118 13 [3,1,0,8,0,10,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81455 : Forces 14 118 12 [3,1,0,8,0,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129565⟩, True.intro⟩, step129566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129567⟩, step129568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81456 : Forces 14 118 12 [3,1,0,8,0,10,0,6,9,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step129569 : Forces 14 118 13 [3,1,0,8,0,10,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129570 : Forces 14 118 13 [3,1,12,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129571 : Forces 14 118 13 [3,1,0,8,12,10,0,6,9,0,11,5,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step129572 : Forces 14 118 13 [3,1,0,8,0,10,12,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129573 : Forces 14 118 13 [3,1,0,8,0,10,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81457 : Forces 14 118 12 [3,1,0,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step129569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129570⟩, True.intro⟩, step129571⟩, True.intro⟩, step129572⟩, True.intro⟩, True.intro⟩, step129573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42628 : Forces 14 118 11 [3,1,0,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81453⟩, True.intro⟩, step81454⟩, True.intro⟩, step81455⟩, True.intro⟩, True.intro⟩, step81456⟩, step81457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81458 : Forces 14 118 12 [3,1,0,8,0,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81459 : Forces 14 118 12 [3,1,11,8,0,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step129574 : Forces 14 118 13 [3,1,0,8,11,0,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129575 : Forces 14 118 13 [3,1,12,8,11,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129576 : Forces 14 118 13 [3,1,0,8,11,12,10,6,9,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129577 : Forces 14 118 13 [3,1,0,8,11,0,10,6,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129578 : Forces 14 118 13 [3,1,0,8,11,0,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81460 : Forces 14 118 12 [3,1,0,8,11,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129575⟩, True.intro⟩, True.intro⟩, step129576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129577⟩, step129578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129579 : Forces 14 118 13 [3,1,0,8,0,11,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129580 : Forces 14 118 13 [3,1,12,8,0,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step158914 : Forces 14 118 14 [3,1,0,8,12,11,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step158915 : Forces 14 118 14 [3,1,13,8,12,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step158916 : Forces 14 118 14 [3,1,0,8,12,11,10,6,9,13,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a46ad034618830c2),(2,p 0xd9ab50d5a462d034518828c2),(2,p 0x6ad624318818c2)] ?_
  decide +kernel

theorem step158917 : Forces 14 118 14 [3,1,0,8,12,11,10,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step129581 : Forces 14 118 13 [3,1,0,8,12,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step158914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158916⟩, step158917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129582 : Forces 14 118 13 [3,1,0,8,0,11,10,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step158918 : Forces 14 118 14 [3,1,0,8,0,11,10,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158919 : Forces 14 118 14 [3,1,13,8,0,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step158920 : Forces 14 118 14 [3,1,0,8,13,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step158921 : Forces 14 118 14 [3,1,0,8,0,11,10,6,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step129583 : Forces 14 118 13 [3,1,0,8,0,11,10,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step158918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158919⟩, True.intro⟩, step158920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81461 : Forces 14 118 12 [3,1,0,8,0,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129580⟩, True.intro⟩, step129581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129582⟩, step129583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81462 : Forces 14 118 12 [3,1,0,8,0,0,10,6,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81463 : Forces 14 118 12 [3,1,0,8,0,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42629 : Forces 14 118 11 [3,1,0,8,0,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81459⟩, True.intro⟩, step81460⟩, step81461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81462⟩, step81463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42630 : Forces 14 118 11 [3,1,0,8,0,0,0,6,9,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x6cd5a86ad235682eaa6414834618828c2),(63,p 0x6cd5a86ad235682aaa2394834518828c2),(625,p 0x6cd5a86ad22d682a9a2394834518828c2),(63,p 0x6cd5a86ad22d682a9a239482c518828c2),(312,p 0x1b316a2689a294824418820c2)] ?_
  decide +kernel

theorem step42631 : Forces 14 118 11 [3,1,0,8,0,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22556 : Forces 14 118 10 [3,1,0,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42626⟩, True.intro⟩, step42627⟩, step42628⟩, step42629⟩, True.intro⟩, True.intro⟩, step42630⟩, step42631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22557 : Forces 14 118 10 [3,1,0,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(179,p 0xd9ab51b35282aaa2414834618830c2),(357,p 0xd9ab51b2d282a9a239482c518828c2),(178,p 0xd9ab51529282689e31482c518820c2),(536,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
