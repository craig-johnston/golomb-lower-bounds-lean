import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152110 : Forces 13 101 11 [1,6,0,0,9,8,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step152111 : Forces 13 101 11 [1,6,10,0,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step232571 : Forces 13 101 12 [1,6,0,10,9,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232572 : Forces 13 101 12 [1,6,11,10,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step232573 : Forces 13 101 12 [1,6,0,10,9,8,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327403 : Forces 13 101 13 [1,6,0,10,9,8,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327404 : Forces 13 101 13 [1,6,12,10,9,8,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step327405 : Forces 13 101 13 [1,6,0,10,9,8,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327406 : Forces 13 101 13 [1,6,0,10,9,8,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232574 : Forces 13 101 12 [1,6,0,10,9,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327405⟩, True.intro⟩, True.intro⟩, step327406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327407 : Forces 13 101 13 [1,6,0,10,9,8,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327408 : Forces 13 101 13 [1,6,12,10,9,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step327409 : Forces 13 101 13 [1,6,0,10,9,8,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327410 : Forces 13 101 13 [1,6,0,10,9,8,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232575 : Forces 13 101 12 [1,6,0,10,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327409⟩, True.intro⟩, step327410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152112 : Forces 13 101 11 [1,6,0,10,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232573⟩, True.intro⟩, step232574⟩, step232575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232576 : Forces 13 101 12 [1,6,0,0,9,8,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232577 : Forces 13 101 12 [1,6,11,0,9,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step327411 : Forces 13 101 13 [1,6,0,11,9,8,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327412 : Forces 13 101 13 [1,6,12,11,9,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step393280 : Forces 13 101 14 [1,6,0,11,9,8,10,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393281 : Forces 13 101 14 [1,6,13,11,9,8,10,4,12,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step393282 : Forces 13 101 14 [1,6,0,11,9,8,10,4,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327413 : Forces 13 101 13 [1,6,0,11,9,8,10,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327414 : Forces 13 101 13 [1,6,0,11,9,8,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232578 : Forces 13 101 12 [1,6,0,11,9,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327413⟩, step327414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327415 : Forces 13 101 13 [1,6,0,0,9,8,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327416 : Forces 13 101 13 [1,6,12,0,9,8,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step393283 : Forces 13 101 14 [1,6,0,12,9,8,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393284 : Forces 13 101 14 [1,6,13,12,9,8,10,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step393285 : Forces 13 101 14 [1,6,0,12,9,8,10,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327417 : Forces 13 101 13 [1,6,0,12,9,8,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327418 : Forces 13 101 13 [1,6,0,0,9,8,10,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232579 : Forces 13 101 12 [1,6,0,0,9,8,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327416⟩, step327417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232580 : Forces 13 101 12 [1,6,0,0,9,8,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152113 : Forces 13 101 11 [1,6,0,0,9,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232577⟩, step232578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232579⟩, step232580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232581 : Forces 13 101 12 [1,6,0,0,9,8,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step232582 : Forces 13 101 12 [1,6,11,0,9,8,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step327419 : Forces 13 101 13 [1,6,0,11,9,8,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393286 : Forces 13 101 14 [1,6,12,11,9,8,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393287 : Forces 13 101 14 [1,6,12,11,9,8,13,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step393288 : Forces 13 101 14 [1,6,12,11,9,8,0,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327420 : Forces 13 101 13 [1,6,12,11,9,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393287⟩, True.intro⟩, True.intro⟩, step393288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327421 : Forces 13 101 13 [1,6,0,11,9,8,12,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327422 : Forces 13 101 13 [1,6,0,11,9,8,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232583 : Forces 13 101 12 [1,6,0,11,9,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327421⟩, True.intro⟩, True.intro⟩, step327422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327423 : Forces 13 101 13 [1,6,0,0,9,8,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327424 : Forces 13 101 13 [1,6,12,0,9,8,11,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step393289 : Forces 13 101 14 [1,6,0,12,9,8,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393290 : Forces 13 101 14 [1,6,13,12,9,8,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step393291 : Forces 13 101 14 [1,6,0,12,9,8,11,4,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step327425 : Forces 13 101 13 [1,6,0,12,9,8,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327426 : Forces 13 101 13 [1,6,0,0,9,8,11,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232584 : Forces 13 101 12 [1,6,0,0,9,8,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327424⟩, step327425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232585 : Forces 13 101 12 [1,6,0,0,9,8,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152114 : Forces 13 101 11 [1,6,0,0,9,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232582⟩, step232583⟩, True.intro⟩, True.intro⟩, step232584⟩, True.intro⟩, True.intro⟩, step232585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232586 : Forces 13 101 12 [1,6,0,0,9,8,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step232587 : Forces 13 101 12 [1,6,11,0,9,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step327427 : Forces 13 101 13 [1,6,0,11,9,8,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step427667 : Forces 13 101 15 [1,6,12,11,9,8,0,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step427668 : Forces 13 101 15 [1,6,12,11,9,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step427669 : Forces 13 101 15 [1,6,12,11,9,8,0,4,14,10,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step393292 : Forces 13 101 14 [1,6,12,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427668⟩, True.intro⟩, step427669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327428 : Forces 13 101 13 [1,6,12,11,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393292
  decide +kernel

theorem step327429 : Forces 13 101 13 [1,6,0,11,9,8,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step427670 : Forces 13 101 15 [1,6,0,11,9,8,0,4,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step427671 : Forces 13 101 15 [1,6,14,11,9,8,0,4,12,10,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step427672 : Forces 13 101 15 [1,6,0,11,9,8,14,4,12,10,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step393293 : Forces 13 101 14 [1,6,0,11,9,8,0,4,12,10,3,2] [] Required := by
  refine splitGap ?_ step427670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327430 : Forces 13 101 13 [1,6,0,11,9,8,0,4,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393293
  decide +kernel

theorem step232588 : Forces 13 101 12 [1,6,0,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327429⟩, True.intro⟩, step327430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232589 : Forces 13 101 12 [1,6,0,0,9,8,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232590 : Forces 13 101 12 [1,6,0,0,9,8,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152115 : Forces 13 101 11 [1,6,0,0,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232587⟩, step232588⟩, True.intro⟩, True.intro⟩, step232589⟩, True.intro⟩, step232590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89409 : Forces 13 101 10 [1,6,0,0,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152111⟩, step152112⟩, True.intro⟩, True.intro⟩, step152113⟩, True.intro⟩, step152114⟩, step152115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152116 : Forces 13 101 11 [1,6,0,0,0,8,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step152117 : Forces 13 101 11 [1,6,10,0,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step232591 : Forces 13 101 12 [1,6,0,10,0,8,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232592 : Forces 13 101 12 [1,6,11,10,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step232593 : Forces 13 101 12 [1,6,0,10,11,8,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step327431 : Forces 13 101 13 [1,6,0,10,0,8,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427673 : Forces 13 101 15 [1,6,12,10,0,8,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427674 : Forces 13 101 15 [1,6,12,10,14,8,9,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step427675 : Forces 13 101 15 [1,6,12,10,0,8,9,4,11,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step393294 : Forces 13 101 14 [1,6,12,10,0,8,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327432 : Forces 13 101 13 [1,6,12,10,0,8,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393294
  decide +kernel

theorem step427676 : Forces 13 101 15 [1,6,0,10,12,8,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427677 : Forces 13 101 15 [1,6,14,10,12,8,9,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427678 : Forces 13 101 15 [1,6,0,10,12,8,9,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step393295 : Forces 13 101 14 [1,6,0,10,12,8,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327433 : Forces 13 101 13 [1,6,0,10,12,8,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393295
  decide +kernel

theorem step327434 : Forces 13 101 13 [1,6,0,10,0,8,9,4,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step232594 : Forces 13 101 12 [1,6,0,10,0,8,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327432⟩, True.intro⟩, step327433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327435 : Forces 13 101 13 [1,6,0,10,0,8,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step327436 : Forces 13 101 13 [1,6,12,10,0,8,9,4,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step442764 : Forces 13 101 16 [1,6,0,10,12,8,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442765 : Forces 13 101 16 [1,6,15,10,12,8,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442766 : Forces 13 101 16 [1,6,0,10,12,8,9,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step427679 : Forces 13 101 15 [1,6,0,10,12,8,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393296 : Forces 13 101 14 [1,6,0,10,12,8,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427679
  decide +kernel

theorem step327437 : Forces 13 101 13 [1,6,0,10,12,8,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393296
  decide +kernel

theorem step327438 : Forces 13 101 13 [1,6,0,10,0,8,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232595 : Forces 13 101 12 [1,6,0,10,0,8,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327436⟩, True.intro⟩, step327437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152118 : Forces 13 101 11 [1,6,0,10,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232592⟩, True.intro⟩, step232593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232594⟩, step232595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232596 : Forces 13 101 12 [1,6,0,0,10,8,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232597 : Forces 13 101 12 [1,6,11,0,10,8,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step232598 : Forces 13 101 12 [1,6,0,11,10,8,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step327439 : Forces 13 101 13 [1,6,0,0,10,8,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327440 : Forces 13 101 13 [1,6,12,0,10,8,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step427680 : Forces 13 101 15 [1,6,0,12,10,8,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427681 : Forces 13 101 15 [1,6,14,12,10,8,9,4,11,0,3,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step427682 : Forces 13 101 15 [1,6,0,12,10,8,9,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step393297 : Forces 13 101 14 [1,6,0,12,10,8,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327441 : Forces 13 101 13 [1,6,0,12,10,8,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393297
  decide +kernel

theorem step327442 : Forces 13 101 13 [1,6,0,0,10,8,9,4,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step232599 : Forces 13 101 12 [1,6,0,0,10,8,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327440⟩, step327441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327443 : Forces 13 101 13 [1,6,0,0,10,8,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step327444 : Forces 13 101 13 [1,6,12,0,10,8,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step442767 : Forces 13 101 16 [1,6,0,12,10,8,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442768 : Forces 13 101 16 [1,6,15,12,10,8,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442769 : Forces 13 101 16 [1,6,0,12,10,8,9,4,15,11,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step427683 : Forces 13 101 15 [1,6,0,12,10,8,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393298 : Forces 13 101 14 [1,6,0,12,10,8,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427683
  decide +kernel

theorem step327445 : Forces 13 101 13 [1,6,0,12,10,8,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393298
  decide +kernel

theorem step327446 : Forces 13 101 13 [1,6,0,0,10,8,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232600 : Forces 13 101 12 [1,6,0,0,10,8,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327444⟩, step327445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152119 : Forces 13 101 11 [1,6,0,0,10,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232597⟩, step232598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232599⟩, step232600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232601 : Forces 13 101 12 [1,6,0,0,0,8,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step232602 : Forces 13 101 12 [1,6,11,0,0,8,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step327447 : Forces 13 101 13 [1,6,0,11,0,8,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327448 : Forces 13 101 13 [1,6,12,11,0,8,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step327449 : Forces 13 101 13 [1,6,0,11,12,8,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step327450 : Forces 13 101 13 [1,6,0,11,0,8,9,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step232603 : Forces 13 101 12 [1,6,0,11,0,8,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327448⟩, True.intro⟩, step327449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327451 : Forces 13 101 13 [1,6,0,0,11,8,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327452 : Forces 13 101 13 [1,6,12,0,11,8,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327453 : Forces 13 101 13 [1,6,0,12,11,8,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step327454 : Forces 13 101 13 [1,6,0,0,11,8,9,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step232604 : Forces 13 101 12 [1,6,0,0,11,8,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327452⟩, step327453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232605 : Forces 13 101 12 [1,6,0,0,0,8,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152120 : Forces 13 101 11 [1,6,0,0,0,8,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232602⟩, step232603⟩, step232604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152121 : Forces 13 101 11 [1,6,0,0,0,8,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89410 : Forces 13 101 10 [1,6,0,0,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152117⟩, step152118⟩, step152119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152120⟩, step152121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152122 : Forces 13 101 11 [1,6,0,0,0,8,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step232606 : Forces 13 101 12 [1,6,10,0,0,8,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step327455 : Forces 13 101 13 [1,6,10,11,0,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427684 : Forces 13 101 15 [1,6,10,11,12,8,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427685 : Forces 13 101 15 [1,6,10,11,12,8,14,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step427686 : Forces 13 101 15 [1,6,10,11,12,8,0,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393299 : Forces 13 101 14 [1,6,10,11,12,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427685⟩, True.intro⟩, True.intro⟩, step427686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327456 : Forces 13 101 13 [1,6,10,11,12,8,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393299
  decide +kernel

theorem step327457 : Forces 13 101 13 [1,6,10,11,0,8,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327458 : Forces 13 101 13 [1,6,10,11,0,8,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232607 : Forces 13 101 12 [1,6,10,11,0,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327456⟩, True.intro⟩, step327457⟩, True.intro⟩, True.intro⟩, step327458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327459 : Forces 13 101 13 [1,6,10,0,11,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427687 : Forces 13 101 15 [1,6,10,12,11,8,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427688 : Forces 13 101 15 [1,6,10,12,11,8,14,4,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step427689 : Forces 13 101 15 [1,6,10,12,11,8,0,4,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393300 : Forces 13 101 14 [1,6,10,12,11,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427688⟩, True.intro⟩, True.intro⟩, step427689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327460 : Forces 13 101 13 [1,6,10,12,11,8,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393300
  decide +kernel

theorem step327461 : Forces 13 101 13 [1,6,10,0,11,8,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327462 : Forces 13 101 13 [1,6,10,0,11,8,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232608 : Forces 13 101 12 [1,6,10,0,11,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327460⟩, True.intro⟩, True.intro⟩, step327461⟩, True.intro⟩, True.intro⟩, step327462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327463 : Forces 13 101 13 [1,6,10,0,0,8,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step427690 : Forces 13 101 15 [1,6,10,12,0,8,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427691 : Forces 13 101 15 [1,6,10,12,14,8,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step427692 : Forces 13 101 15 [1,6,10,12,0,8,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393301 : Forces 13 101 14 [1,6,10,12,0,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327464 : Forces 13 101 13 [1,6,10,12,0,8,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393301
  decide +kernel

theorem step427693 : Forces 13 101 15 [1,6,10,0,12,8,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427694 : Forces 13 101 15 [1,6,10,14,12,8,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427695 : Forces 13 101 15 [1,6,10,0,12,8,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393302 : Forces 13 101 14 [1,6,10,0,12,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327465 : Forces 13 101 13 [1,6,10,0,12,8,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393302
  decide +kernel

theorem step327466 : Forces 13 101 13 [1,6,10,0,0,8,11,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232609 : Forces 13 101 12 [1,6,10,0,0,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327464⟩, step327465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232610 : Forces 13 101 12 [1,6,10,0,0,8,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152123 : Forces 13 101 11 [1,6,10,0,0,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232607⟩, step232608⟩, True.intro⟩, step232609⟩, True.intro⟩, True.intro⟩, step232610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232611 : Forces 13 101 12 [1,6,0,10,0,8,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327467 : Forces 13 101 13 [1,6,11,10,0,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427696 : Forces 13 101 15 [1,6,11,10,12,8,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427697 : Forces 13 101 15 [1,6,11,10,12,8,14,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step427698 : Forces 13 101 15 [1,6,11,10,12,8,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393303 : Forces 13 101 14 [1,6,11,10,12,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427697⟩, True.intro⟩, True.intro⟩, step427698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327468 : Forces 13 101 13 [1,6,11,10,12,8,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393303
  decide +kernel

theorem step427699 : Forces 13 101 15 [1,6,11,10,0,8,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427700 : Forces 13 101 15 [1,6,11,10,14,8,12,4,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step427701 : Forces 13 101 15 [1,6,11,10,0,8,12,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393304 : Forces 13 101 14 [1,6,11,10,0,8,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327469 : Forces 13 101 13 [1,6,11,10,0,8,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393304
  decide +kernel

theorem step327470 : Forces 13 101 13 [1,6,11,10,0,8,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232612 : Forces 13 101 12 [1,6,11,10,0,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327468⟩, True.intro⟩, step327469⟩, True.intro⟩, True.intro⟩, step327470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327471 : Forces 13 101 13 [1,6,0,10,11,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327472 : Forces 13 101 13 [1,6,12,10,11,8,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427702 : Forces 13 101 15 [1,6,0,10,11,8,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427703 : Forces 13 101 15 [1,6,14,10,11,8,12,4,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427704 : Forces 13 101 15 [1,6,0,10,11,8,12,4,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393305 : Forces 13 101 14 [1,6,0,10,11,8,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327473 : Forces 13 101 13 [1,6,0,10,11,8,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393305
  decide +kernel

theorem step327474 : Forces 13 101 13 [1,6,0,10,11,8,0,4,9,12,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step232613 : Forces 13 101 12 [1,6,0,10,11,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327473⟩, True.intro⟩, True.intro⟩, step327474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327475 : Forces 13 101 13 [1,6,0,10,0,8,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327476 : Forces 13 101 13 [1,6,12,10,0,8,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step427705 : Forces 13 101 15 [1,6,0,10,12,8,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427706 : Forces 13 101 15 [1,6,14,10,12,8,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427707 : Forces 13 101 15 [1,6,0,10,12,8,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393306 : Forces 13 101 14 [1,6,0,10,12,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327477 : Forces 13 101 13 [1,6,0,10,12,8,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393306
  decide +kernel

theorem step327478 : Forces 13 101 13 [1,6,0,10,0,8,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232614 : Forces 13 101 12 [1,6,0,10,0,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327476⟩, True.intro⟩, step327477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232615 : Forces 13 101 12 [1,6,0,10,0,8,0,4,9,11,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e314824418820c2),(3333,p 0xe738529418c6),(1112,p 0x294a)] ?_
  decide +kernel

theorem step152124 : Forces 13 101 11 [1,6,0,10,0,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232612⟩, True.intro⟩, step232613⟩, True.intro⟩, step232614⟩, True.intro⟩, True.intro⟩, step232615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232616 : Forces 13 101 12 [1,6,0,0,10,8,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step232617 : Forces 13 101 12 [1,6,11,0,10,8,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step327479 : Forces 13 101 13 [1,6,0,11,10,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327480 : Forces 13 101 13 [1,6,12,11,10,8,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step427708 : Forces 13 101 15 [1,6,0,11,10,8,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427709 : Forces 13 101 15 [1,6,14,11,10,8,12,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step427710 : Forces 13 101 15 [1,6,0,11,10,8,12,4,9,14,3,2] [] Required := by
  refine collision 4 7 7 11 30 ?_
  decide +kernel

theorem step393307 : Forces 13 101 14 [1,6,0,11,10,8,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327481 : Forces 13 101 13 [1,6,0,11,10,8,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393307
  decide +kernel

theorem step327482 : Forces 13 101 13 [1,6,0,11,10,8,0,4,9,12,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step232618 : Forces 13 101 12 [1,6,0,11,10,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327481⟩, True.intro⟩, True.intro⟩, step327482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327483 : Forces 13 101 13 [1,6,0,0,10,8,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327484 : Forces 13 101 13 [1,6,12,0,10,8,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step427711 : Forces 13 101 15 [1,6,0,12,10,8,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427712 : Forces 13 101 15 [1,6,14,12,10,8,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step427713 : Forces 13 101 15 [1,6,0,12,10,8,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393308 : Forces 13 101 14 [1,6,0,12,10,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327485 : Forces 13 101 13 [1,6,0,12,10,8,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393308
  decide +kernel

theorem step327486 : Forces 13 101 13 [1,6,0,0,10,8,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232619 : Forces 13 101 12 [1,6,0,0,10,8,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327484⟩, step327485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232620 : Forces 13 101 12 [1,6,0,0,10,8,0,4,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152125 : Forces 13 101 11 [1,6,0,0,10,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232617⟩, step232618⟩, True.intro⟩, True.intro⟩, step232619⟩, True.intro⟩, True.intro⟩, step232620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232621 : Forces 13 101 12 [1,6,0,0,0,8,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step232622 : Forces 13 101 12 [1,6,11,0,0,8,10,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step327487 : Forces 13 101 13 [1,6,0,11,0,8,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327488 : Forces 13 101 13 [1,6,12,11,0,8,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step327489 : Forces 13 101 13 [1,6,0,11,12,8,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step327490 : Forces 13 101 13 [1,6,0,11,0,8,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step232623 : Forces 13 101 12 [1,6,0,11,0,8,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327488⟩, True.intro⟩, step327489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327491 : Forces 13 101 13 [1,6,0,0,11,8,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327492 : Forces 13 101 13 [1,6,12,0,11,8,10,4,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step327493 : Forces 13 101 13 [1,6,0,12,11,8,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step327494 : Forces 13 101 13 [1,6,0,0,11,8,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step232624 : Forces 13 101 12 [1,6,0,0,11,8,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327492⟩, step327493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232625 : Forces 13 101 12 [1,6,0,0,0,8,10,4,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152126 : Forces 13 101 11 [1,6,0,0,0,8,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232622⟩, step232623⟩, step232624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152127 : Forces 13 101 11 [1,6,0,0,0,8,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89411 : Forces 13 101 10 [1,6,0,0,0,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152123⟩, step152124⟩, step152125⟩, True.intro⟩, step152126⟩, True.intro⟩, True.intro⟩, step152127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152128 : Forces 13 101 11 [1,6,0,0,0,8,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step232626 : Forces 13 101 12 [1,6,10,0,0,8,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step393309 : Forces 13 101 14 [1,6,10,11,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step393310 : Forces 13 101 14 [1,6,10,11,13,8,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step393311 : Forces 13 101 14 [1,6,10,11,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393312 : Forces 13 101 14 [1,6,10,11,0,8,0,4,13,9,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step327495 : Forces 13 101 13 [1,6,10,11,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393310⟩, True.intro⟩, step393311⟩, True.intro⟩, step393312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232627 : Forces 13 101 12 [1,6,10,11,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327495
  decide +kernel

theorem step393313 : Forces 13 101 14 [1,6,10,0,11,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442770 : Forces 13 101 16 [1,6,10,13,11,8,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442771 : Forces 13 101 16 [1,6,10,13,11,8,15,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442772 : Forces 13 101 16 [1,6,10,13,11,8,0,4,15,9,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step427714 : Forces 13 101 15 [1,6,10,13,11,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442771⟩, True.intro⟩, step442772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393314 : Forces 13 101 14 [1,6,10,13,11,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427714
  decide +kernel

theorem step393315 : Forces 13 101 14 [1,6,10,0,11,8,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393316 : Forces 13 101 14 [1,6,10,0,11,8,0,4,13,9,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step327496 : Forces 13 101 13 [1,6,10,0,11,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393314⟩, True.intro⟩, True.intro⟩, step393315⟩, True.intro⟩, step393316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232628 : Forces 13 101 12 [1,6,10,0,11,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327496
  decide +kernel

theorem step232629 : Forces 13 101 12 [1,6,10,0,0,8,11,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step232630 : Forces 13 101 12 [1,6,10,0,0,8,0,4,11,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step152129 : Forces 13 101 11 [1,6,10,0,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232627⟩, step232628⟩, True.intro⟩, step232629⟩, True.intro⟩, step232630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232631 : Forces 13 101 12 [1,6,0,10,0,8,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393317 : Forces 13 101 14 [1,6,11,10,0,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step393318 : Forces 13 101 14 [1,6,11,10,13,8,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step393319 : Forces 13 101 14 [1,6,11,10,0,8,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393320 : Forces 13 101 14 [1,6,11,10,0,8,0,4,13,9,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step327497 : Forces 13 101 13 [1,6,11,10,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393318⟩, True.intro⟩, step393319⟩, True.intro⟩, step393320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232632 : Forces 13 101 12 [1,6,11,10,0,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327497
  decide +kernel

theorem step393321 : Forces 13 101 14 [1,6,0,10,11,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393322 : Forces 13 101 14 [1,6,13,10,11,8,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step393323 : Forces 13 101 14 [1,6,0,10,11,8,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step393324 : Forces 13 101 14 [1,6,0,10,11,8,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327498 : Forces 13 101 13 [1,6,0,10,11,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393323⟩, True.intro⟩, step393324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232633 : Forces 13 101 12 [1,6,0,10,11,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327498
  decide +kernel

theorem step393325 : Forces 13 101 14 [1,6,0,10,0,8,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step393326 : Forces 13 101 14 [1,6,13,10,0,8,11,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step393327 : Forces 13 101 14 [1,6,0,10,13,8,11,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step393328 : Forces 13 101 14 [1,6,0,10,0,8,11,4,13,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step327499 : Forces 13 101 13 [1,6,0,10,0,8,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393326⟩, True.intro⟩, step393327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232634 : Forces 13 101 12 [1,6,0,10,0,8,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327499
  decide +kernel

theorem step232635 : Forces 13 101 12 [1,6,0,10,0,8,0,4,11,9,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e314824418820c2),(3333,p 0xe738529418c6),(1112,p 0x294a)] ?_
  decide +kernel

theorem step152130 : Forces 13 101 11 [1,6,0,10,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232632⟩, True.intro⟩, step232633⟩, True.intro⟩, step232634⟩, True.intro⟩, step232635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232636 : Forces 13 101 12 [1,6,0,0,10,8,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step232637 : Forces 13 101 12 [1,6,11,0,10,8,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step393329 : Forces 13 101 14 [1,6,0,11,10,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442773 : Forces 13 101 16 [1,6,13,11,10,8,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442774 : Forces 13 101 16 [1,6,13,11,10,8,15,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step442775 : Forces 13 101 16 [1,6,13,11,10,8,0,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step427715 : Forces 13 101 15 [1,6,13,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442774⟩, True.intro⟩, step442775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393330 : Forces 13 101 14 [1,6,13,11,10,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427715
  decide +kernel

theorem step393331 : Forces 13 101 14 [1,6,0,11,10,8,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step393332 : Forces 13 101 14 [1,6,0,11,10,8,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327500 : Forces 13 101 13 [1,6,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393331⟩, True.intro⟩, step393332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232638 : Forces 13 101 12 [1,6,0,11,10,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327500
  decide +kernel

theorem step393333 : Forces 13 101 14 [1,6,0,0,10,8,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step393334 : Forces 13 101 14 [1,6,13,0,10,8,11,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step393335 : Forces 13 101 14 [1,6,0,13,10,8,11,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step393336 : Forces 13 101 14 [1,6,0,0,10,8,11,4,13,9,3,2] [] Required := by
  refine collision 4 7 7 11 29 ?_
  decide +kernel

theorem step327501 : Forces 13 101 13 [1,6,0,0,10,8,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393334⟩, step393335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232639 : Forces 13 101 12 [1,6,0,0,10,8,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327501
  decide +kernel

theorem step232640 : Forces 13 101 12 [1,6,0,0,10,8,0,4,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152131 : Forces 13 101 11 [1,6,0,0,10,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232637⟩, step232638⟩, True.intro⟩, True.intro⟩, step232639⟩, True.intro⟩, step232640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152132 : Forces 13 101 11 [1,6,0,0,0,8,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152133 : Forces 13 101 11 [1,6,0,0,0,8,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89412 : Forces 13 101 10 [1,6,0,0,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152129⟩, step152130⟩, step152131⟩, True.intro⟩, step152132⟩, True.intro⟩, step152133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
