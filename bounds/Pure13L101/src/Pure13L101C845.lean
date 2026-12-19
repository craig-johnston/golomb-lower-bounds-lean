import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32239 : Forces 13 101 9 [1,3,0,6,0,5,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32240 : Forces 13 101 9 [1,3,8,6,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x6534d11ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step125452 : Forces 13 101 11 [1,3,0,6,8,5,0,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step125453 : Forces 13 101 11 [1,3,10,6,8,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step199548 : Forces 13 101 12 [1,3,0,6,8,5,10,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step199549 : Forces 13 101 12 [1,3,11,6,8,5,10,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step199550 : Forces 13 101 12 [1,3,0,6,8,5,10,11,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98940949c4a4c34618830c2),(1667,p 0x2a4a52)] ?_
  decide +kernel

theorem step289406 : Forces 13 101 13 [1,3,0,6,8,5,10,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289407 : Forces 13 101 13 [1,3,12,6,8,5,10,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step289408 : Forces 13 101 13 [1,3,0,6,8,5,10,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step289409 : Forces 13 101 13 [1,3,0,6,8,5,10,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step199551 : Forces 13 101 12 [1,3,0,6,8,5,10,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step289406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289408⟩, True.intro⟩, step289409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289410 : Forces 13 101 13 [1,3,0,6,8,5,10,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step289411 : Forces 13 101 13 [1,3,12,6,8,5,10,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step289412 : Forces 13 101 13 [1,3,0,6,8,5,10,12,0,11,7,2] [] Required := by
  refine priced 9998 [(833,p 0xc94940949c4a4c34618830c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step289413 : Forces 13 101 13 [1,3,0,6,8,5,10,0,12,11,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step199552 : Forces 13 101 12 [1,3,0,6,8,5,10,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step289410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289412⟩, step289413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125454 : Forces 13 101 11 [1,3,0,6,8,5,10,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step199548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199550⟩, step199551⟩, step199552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199553 : Forces 13 101 12 [1,3,0,6,8,5,0,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199554 : Forces 13 101 12 [1,3,11,6,8,5,0,10,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step289414 : Forces 13 101 13 [1,3,0,6,8,5,11,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289415 : Forces 13 101 13 [1,3,12,6,8,5,11,10,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step289416 : Forces 13 101 13 [1,3,0,6,8,5,11,10,12,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step289417 : Forces 13 101 13 [1,3,0,6,8,5,11,10,0,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199555 : Forces 13 101 12 [1,3,0,6,8,5,11,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step289414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289416⟩, step289417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289418 : Forces 13 101 13 [1,3,0,6,8,5,0,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289419 : Forces 13 101 13 [1,3,12,6,8,5,0,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step289420 : Forces 13 101 13 [1,3,0,6,8,5,12,10,11,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step289421 : Forces 13 101 13 [1,3,0,6,8,5,0,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step199556 : Forces 13 101 12 [1,3,0,6,8,5,0,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step289418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289420⟩, True.intro⟩, True.intro⟩, step289421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289422 : Forces 13 101 13 [1,3,0,6,8,5,0,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289423 : Forces 13 101 13 [1,3,12,6,8,5,0,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step436409 : Forces 13 101 16 [1,3,0,6,8,5,12,10,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436410 : Forces 13 101 16 [1,3,15,6,8,5,12,10,0,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436411 : Forces 13 101 16 [1,3,0,6,8,5,12,10,15,11,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step414101 : Forces 13 101 15 [1,3,0,6,8,5,12,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step436409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368954 : Forces 13 101 14 [1,3,0,6,8,5,12,10,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step414101
  decide +kernel

theorem step289424 : Forces 13 101 13 [1,3,0,6,8,5,12,10,0,11,7,2] [] Required := by
  refine advance 4 6 ?_ step368954
  decide +kernel

theorem step436412 : Forces 13 101 16 [1,3,0,6,8,5,0,10,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436413 : Forces 13 101 16 [1,3,15,6,8,5,0,10,12,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436414 : Forces 13 101 16 [1,3,0,6,8,5,15,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step414102 : Forces 13 101 15 [1,3,0,6,8,5,0,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step436412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368955 : Forces 13 101 14 [1,3,0,6,8,5,0,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step414102
  decide +kernel

theorem step289425 : Forces 13 101 13 [1,3,0,6,8,5,0,10,12,11,7,2] [] Required := by
  refine advance 4 6 ?_ step368955
  decide +kernel

theorem step199557 : Forces 13 101 12 [1,3,0,6,8,5,0,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step289422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289424⟩, True.intro⟩, step289425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125455 : Forces 13 101 11 [1,3,0,6,8,5,0,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step199553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199555⟩, True.intro⟩, step199556⟩, step199557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199558 : Forces 13 101 12 [1,3,0,6,8,5,0,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199559 : Forces 13 101 12 [1,3,11,6,8,5,0,0,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step289426 : Forces 13 101 13 [1,3,0,6,8,5,11,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289427 : Forces 13 101 13 [1,3,12,6,8,5,11,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step289428 : Forces 13 101 13 [1,3,0,6,8,5,11,12,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step289429 : Forces 13 101 13 [1,3,0,6,8,5,11,0,10,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step199560 : Forces 13 101 12 [1,3,0,6,8,5,11,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step289426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289428⟩, True.intro⟩, step289429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289430 : Forces 13 101 13 [1,3,0,6,8,5,0,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289431 : Forces 13 101 13 [1,3,12,6,8,5,0,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step289432 : Forces 13 101 13 [1,3,0,6,8,5,12,11,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step289433 : Forces 13 101 13 [1,3,0,6,8,5,0,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step199561 : Forces 13 101 12 [1,3,0,6,8,5,0,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step289430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289432⟩, True.intro⟩, True.intro⟩, step289433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289434 : Forces 13 101 13 [1,3,0,6,8,5,0,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step289435 : Forces 13 101 13 [1,3,12,6,8,5,0,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step436415 : Forces 13 101 16 [1,3,0,6,8,5,12,0,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436416 : Forces 13 101 16 [1,3,15,6,8,5,12,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436417 : Forces 13 101 16 [1,3,0,6,8,5,12,15,10,11,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step414103 : Forces 13 101 15 [1,3,0,6,8,5,12,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step436415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368956 : Forces 13 101 14 [1,3,0,6,8,5,12,0,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step414103
  decide +kernel

theorem step289436 : Forces 13 101 13 [1,3,0,6,8,5,12,0,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step368956
  decide +kernel

theorem step436418 : Forces 13 101 16 [1,3,0,6,8,5,0,12,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436419 : Forces 13 101 16 [1,3,15,6,8,5,0,12,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436420 : Forces 13 101 16 [1,3,0,6,8,5,15,12,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step414104 : Forces 13 101 15 [1,3,0,6,8,5,0,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step436418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368957 : Forces 13 101 14 [1,3,0,6,8,5,0,12,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step414104
  decide +kernel

theorem step289437 : Forces 13 101 13 [1,3,0,6,8,5,0,12,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step368957
  decide +kernel

theorem step199562 : Forces 13 101 12 [1,3,0,6,8,5,0,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step289434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289436⟩, step289437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125456 : Forces 13 101 11 [1,3,0,6,8,5,0,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step199558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199560⟩, step199561⟩, True.intro⟩, step199562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125457 : Forces 13 101 11 [1,3,0,6,8,5,0,0,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step68677 : Forces 13 101 10 [1,3,0,6,8,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125454⟩, step125455⟩, step125456⟩, step125457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32241 : Forces 13 101 9 [1,3,0,6,8,5,0,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68677
  decide +kernel

theorem step125458 : Forces 13 101 11 [1,3,0,6,0,5,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step125459 : Forces 13 101 11 [1,3,10,6,0,5,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step199563 : Forces 13 101 12 [1,3,0,6,10,5,8,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step199564 : Forces 13 101 12 [1,3,11,6,10,5,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step289438 : Forces 13 101 13 [1,3,0,6,10,5,8,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289439 : Forces 13 101 13 [1,3,12,6,10,5,8,11,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289440 : Forces 13 101 13 [1,3,0,6,10,5,8,11,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step289441 : Forces 13 101 13 [1,3,0,6,10,5,8,11,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199565 : Forces 13 101 12 [1,3,0,6,10,5,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step289438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289440⟩, step289441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289442 : Forces 13 101 13 [1,3,0,6,10,5,8,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289443 : Forces 13 101 13 [1,3,12,6,10,5,8,0,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289444 : Forces 13 101 13 [1,3,0,6,10,5,8,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step289445 : Forces 13 101 13 [1,3,0,6,10,5,8,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199566 : Forces 13 101 12 [1,3,0,6,10,5,8,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step289442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289444⟩, True.intro⟩, step289445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289446 : Forces 13 101 13 [1,3,0,6,10,5,8,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step289447 : Forces 13 101 13 [1,3,12,6,10,5,8,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step289448 : Forces 13 101 13 [1,3,0,6,10,5,8,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step289449 : Forces 13 101 13 [1,3,0,6,10,5,8,0,12,11,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step199567 : Forces 13 101 12 [1,3,0,6,10,5,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step289446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289448⟩, step289449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125460 : Forces 13 101 11 [1,3,0,6,10,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step199563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199565⟩, step199566⟩, step199567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199568 : Forces 13 101 12 [1,3,0,6,0,5,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199569 : Forces 13 101 12 [1,3,11,6,0,5,8,10,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step289450 : Forces 13 101 13 [1,3,0,6,11,5,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289451 : Forces 13 101 13 [1,3,12,6,11,5,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step289452 : Forces 13 101 13 [1,3,0,6,11,5,8,10,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step414105 : Forces 13 101 15 [1,3,0,6,11,5,8,10,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414106 : Forces 13 101 15 [1,3,14,6,11,5,8,10,0,12,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step414107 : Forces 13 101 15 [1,3,0,6,11,5,8,10,14,12,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step368958 : Forces 13 101 14 [1,3,0,6,11,5,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step414105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289453 : Forces 13 101 13 [1,3,0,6,11,5,8,10,0,12,7,2] [] Required := by
  refine advance 5 7 ?_ step368958
  decide +kernel

theorem step199570 : Forces 13 101 12 [1,3,0,6,11,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step289450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289452⟩, step289453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289454 : Forces 13 101 13 [1,3,0,6,0,5,8,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289455 : Forces 13 101 13 [1,3,12,6,0,5,8,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step289456 : Forces 13 101 13 [1,3,0,6,12,5,8,10,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step289457 : Forces 13 101 13 [1,3,0,6,0,5,8,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step199571 : Forces 13 101 12 [1,3,0,6,0,5,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step289454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289455⟩, True.intro⟩, step289456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199572 : Forces 13 101 12 [1,3,0,6,0,5,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step125461 : Forces 13 101 11 [1,3,0,6,0,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step199568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199569⟩, True.intro⟩, step199570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199571⟩, step199572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199573 : Forces 13 101 12 [1,3,0,6,0,5,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step199574 : Forces 13 101 12 [1,3,11,6,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x19294926420e21061e3148),(1,p 0x19294926420e21061a2948)] ?_
  decide +kernel

theorem step289458 : Forces 13 101 13 [1,3,0,6,11,5,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289459 : Forces 13 101 13 [1,3,12,6,11,5,8,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step289460 : Forces 13 101 13 [1,3,0,6,11,5,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step289461 : Forces 13 101 13 [1,3,0,6,11,5,8,0,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step199575 : Forces 13 101 12 [1,3,0,6,11,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step289458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289460⟩, True.intro⟩, step289461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289462 : Forces 13 101 13 [1,3,0,6,0,5,8,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289463 : Forces 13 101 13 [1,3,12,6,0,5,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step414108 : Forces 13 101 15 [1,3,0,6,12,5,8,11,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414109 : Forces 13 101 15 [1,3,14,6,12,5,8,11,10,0,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step414110 : Forces 13 101 15 [1,3,0,6,12,5,8,11,10,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step368959 : Forces 13 101 14 [1,3,0,6,12,5,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step414108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289464 : Forces 13 101 13 [1,3,0,6,12,5,8,11,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step368959
  decide +kernel

theorem step289465 : Forces 13 101 13 [1,3,0,6,0,5,8,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step199576 : Forces 13 101 12 [1,3,0,6,0,5,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step289462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289463⟩, True.intro⟩, step289464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289466 : Forces 13 101 13 [1,3,0,6,0,5,8,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289467 : Forces 13 101 13 [1,3,12,6,0,5,8,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step289468 : Forces 13 101 13 [1,3,0,6,12,5,8,0,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step289469 : Forces 13 101 13 [1,3,0,6,0,5,8,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199577 : Forces 13 101 12 [1,3,0,6,0,5,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step289466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289467⟩, True.intro⟩, step289468⟩, True.intro⟩, True.intro⟩, step289469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125462 : Forces 13 101 11 [1,3,0,6,0,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step199573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199574⟩, True.intro⟩, step199575⟩, True.intro⟩, True.intro⟩, step199576⟩, True.intro⟩, step199577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199578 : Forces 13 101 12 [1,3,0,6,0,5,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step199579 : Forces 13 101 12 [1,3,11,6,0,5,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199580 : Forces 13 101 12 [1,3,0,6,11,5,8,0,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step199581 : Forces 13 101 12 [1,3,0,6,0,5,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289470 : Forces 13 101 13 [1,3,0,6,0,5,8,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289471 : Forces 13 101 13 [1,3,12,6,0,5,8,0,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step289472 : Forces 13 101 13 [1,3,0,6,12,5,8,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step414111 : Forces 13 101 15 [1,3,0,6,0,5,8,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414112 : Forces 13 101 15 [1,3,14,6,0,5,8,12,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414113 : Forces 13 101 15 [1,3,0,6,14,5,8,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step368960 : Forces 13 101 14 [1,3,0,6,0,5,8,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step414111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414112⟩, True.intro⟩, step414113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289473 : Forces 13 101 13 [1,3,0,6,0,5,8,12,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step368960
  decide +kernel

theorem step199582 : Forces 13 101 12 [1,3,0,6,0,5,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step289470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289471⟩, True.intro⟩, step289472⟩, True.intro⟩, True.intro⟩, step289473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125463 : Forces 13 101 11 [1,3,0,6,0,5,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step199578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199579⟩, True.intro⟩, step199580⟩, True.intro⟩, True.intro⟩, step199581⟩, step199582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68678 : Forces 13 101 10 [1,3,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125459⟩, True.intro⟩, step125460⟩, True.intro⟩, True.intro⟩, step125461⟩, step125462⟩, step125463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32242 : Forces 13 101 9 [1,3,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68678
  decide +kernel

theorem step125464 : Forces 13 101 11 [1,3,0,6,0,5,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125465 : Forces 13 101 11 [1,3,10,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step199583 : Forces 13 101 12 [1,3,0,6,10,5,0,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199584 : Forces 13 101 12 [1,3,11,6,10,5,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199585 : Forces 13 101 12 [1,3,0,6,10,5,11,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step289474 : Forces 13 101 13 [1,3,0,6,10,5,0,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289475 : Forces 13 101 13 [1,3,12,6,10,5,0,8,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368961 : Forces 13 101 14 [1,3,0,6,10,5,12,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368962 : Forces 13 101 14 [1,3,13,6,10,5,12,8,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step368963 : Forces 13 101 14 [1,3,0,6,10,5,12,8,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step289476 : Forces 13 101 13 [1,3,0,6,10,5,12,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step368961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289477 : Forces 13 101 13 [1,3,0,6,10,5,0,8,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199586 : Forces 13 101 12 [1,3,0,6,10,5,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step289474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289476⟩, True.intro⟩, True.intro⟩, step289477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289478 : Forces 13 101 13 [1,3,0,6,10,5,0,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289479 : Forces 13 101 13 [1,3,12,6,10,5,0,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step289480 : Forces 13 101 13 [1,3,0,6,10,5,12,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step289481 : Forces 13 101 13 [1,3,0,6,10,5,0,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199587 : Forces 13 101 12 [1,3,0,6,10,5,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step289478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289480⟩, True.intro⟩, step289481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125466 : Forces 13 101 11 [1,3,0,6,10,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step199583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199585⟩, True.intro⟩, step199586⟩, step199587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199588 : Forces 13 101 12 [1,3,0,6,0,5,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199589 : Forces 13 101 12 [1,3,11,6,0,5,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step289482 : Forces 13 101 13 [1,3,0,6,11,5,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289483 : Forces 13 101 13 [1,3,12,6,11,5,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step368964 : Forces 13 101 14 [1,3,0,6,11,5,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368965 : Forces 13 101 14 [1,3,13,6,11,5,10,8,12,0,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step368966 : Forces 13 101 14 [1,3,0,6,11,5,10,8,12,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step289484 : Forces 13 101 13 [1,3,0,6,11,5,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step368964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368967 : Forces 13 101 14 [1,3,0,6,11,5,10,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368968 : Forces 13 101 14 [1,3,13,6,11,5,10,8,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368969 : Forces 13 101 14 [1,3,0,6,11,5,10,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step289485 : Forces 13 101 13 [1,3,0,6,11,5,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step368967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199590 : Forces 13 101 12 [1,3,0,6,11,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step289482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289484⟩, step289485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289486 : Forces 13 101 13 [1,3,0,6,0,5,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289487 : Forces 13 101 13 [1,3,12,6,0,5,10,8,11,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step289488 : Forces 13 101 13 [1,3,0,6,12,5,10,8,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step289489 : Forces 13 101 13 [1,3,0,6,0,5,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step199591 : Forces 13 101 12 [1,3,0,6,0,5,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step289486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289487⟩, True.intro⟩, step289488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199592 : Forces 13 101 12 [1,3,0,6,0,5,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step125467 : Forces 13 101 11 [1,3,0,6,0,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step199588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199589⟩, True.intro⟩, step199590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199591⟩, step199592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199593 : Forces 13 101 12 [1,3,0,6,0,5,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199594 : Forces 13 101 12 [1,3,11,6,0,5,0,8,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step289490 : Forces 13 101 13 [1,3,0,6,11,5,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289491 : Forces 13 101 13 [1,3,12,6,11,5,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289492 : Forces 13 101 13 [1,3,0,6,11,5,12,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step289493 : Forces 13 101 13 [1,3,0,6,11,5,0,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step199595 : Forces 13 101 12 [1,3,0,6,11,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step289490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289492⟩, True.intro⟩, True.intro⟩, step289493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289494 : Forces 13 101 13 [1,3,0,6,0,5,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289495 : Forces 13 101 13 [1,3,12,6,0,5,11,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289496 : Forces 13 101 13 [1,3,0,6,12,5,11,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step289497 : Forces 13 101 13 [1,3,0,6,0,5,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step199596 : Forces 13 101 12 [1,3,0,6,0,5,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step289494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289495⟩, True.intro⟩, step289496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199597 : Forces 13 101 12 [1,3,0,6,0,5,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step125468 : Forces 13 101 11 [1,3,0,6,0,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step199593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199594⟩, True.intro⟩, step199595⟩, True.intro⟩, step199596⟩, True.intro⟩, True.intro⟩, step199597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199598 : Forces 13 101 12 [1,3,0,6,0,5,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199599 : Forces 13 101 12 [1,3,11,6,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199600 : Forces 13 101 12 [1,3,0,6,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step199601 : Forces 13 101 12 [1,3,0,6,0,5,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199602 : Forces 13 101 12 [1,3,0,6,0,5,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125469 : Forces 13 101 11 [1,3,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step199598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199599⟩, True.intro⟩, step199600⟩, True.intro⟩, step199601⟩, True.intro⟩, step199602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68679 : Forces 13 101 10 [1,3,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step125464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125465⟩, True.intro⟩, step125466⟩, True.intro⟩, step125467⟩, True.intro⟩, step125468⟩, step125469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32243 : Forces 13 101 9 [1,3,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68679
  decide +kernel

theorem step125470 : Forces 13 101 11 [1,3,0,6,0,5,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125471 : Forces 13 101 11 [1,3,10,6,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step199603 : Forces 13 101 12 [1,3,0,6,10,5,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199604 : Forces 13 101 12 [1,3,11,6,10,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199605 : Forces 13 101 12 [1,3,0,6,10,5,11,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step289498 : Forces 13 101 13 [1,3,0,6,10,5,0,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289499 : Forces 13 101 13 [1,3,12,6,10,5,0,11,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368970 : Forces 13 101 14 [1,3,0,6,10,5,12,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368971 : Forces 13 101 14 [1,3,13,6,10,5,12,11,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step368972 : Forces 13 101 14 [1,3,0,6,10,5,12,11,8,13,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step289500 : Forces 13 101 13 [1,3,0,6,10,5,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step368970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289501 : Forces 13 101 13 [1,3,0,6,10,5,0,11,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199606 : Forces 13 101 12 [1,3,0,6,10,5,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step289498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289500⟩, True.intro⟩, True.intro⟩, step289501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289502 : Forces 13 101 13 [1,3,0,6,10,5,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step289503 : Forces 13 101 13 [1,3,12,6,10,5,0,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step368973 : Forces 13 101 14 [1,3,0,6,10,5,12,0,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368974 : Forces 13 101 14 [1,3,13,6,10,5,12,0,8,11,7,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step368975 : Forces 13 101 14 [1,3,0,6,10,5,12,13,8,11,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step289504 : Forces 13 101 13 [1,3,0,6,10,5,12,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step368973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289505 : Forces 13 101 13 [1,3,0,6,10,5,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199607 : Forces 13 101 12 [1,3,0,6,10,5,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step289502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289504⟩, step289505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125472 : Forces 13 101 11 [1,3,0,6,10,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step199603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199605⟩, step199606⟩, True.intro⟩, step199607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199608 : Forces 13 101 12 [1,3,0,6,0,5,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step199609 : Forces 13 101 12 [1,3,11,6,0,5,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step289506 : Forces 13 101 13 [1,3,0,6,11,5,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289507 : Forces 13 101 13 [1,3,12,6,11,5,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step289508 : Forces 13 101 13 [1,3,0,6,11,5,10,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step368976 : Forces 13 101 14 [1,3,0,6,11,5,10,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368977 : Forces 13 101 14 [1,3,13,6,11,5,10,0,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368978 : Forces 13 101 14 [1,3,0,6,11,5,10,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step289509 : Forces 13 101 13 [1,3,0,6,11,5,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step368976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199610 : Forces 13 101 12 [1,3,0,6,11,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step289506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289508⟩, True.intro⟩, step289509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289510 : Forces 13 101 13 [1,3,0,6,0,5,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289511 : Forces 13 101 13 [1,3,12,6,0,5,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step368979 : Forces 13 101 14 [1,3,0,6,12,5,10,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368980 : Forces 13 101 14 [1,3,13,6,12,5,10,11,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step368981 : Forces 13 101 14 [1,3,0,6,12,5,10,11,8,13,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step289512 : Forces 13 101 13 [1,3,0,6,12,5,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step368979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289513 : Forces 13 101 13 [1,3,0,6,0,5,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199611 : Forces 13 101 12 [1,3,0,6,0,5,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step289510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289511⟩, True.intro⟩, step289512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289514 : Forces 13 101 13 [1,3,0,6,0,5,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289515 : Forces 13 101 13 [1,3,12,6,0,5,10,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step289516 : Forces 13 101 13 [1,3,0,6,12,5,10,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step289517 : Forces 13 101 13 [1,3,0,6,0,5,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199612 : Forces 13 101 12 [1,3,0,6,0,5,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step289514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289515⟩, True.intro⟩, step289516⟩, True.intro⟩, True.intro⟩, step289517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125473 : Forces 13 101 11 [1,3,0,6,0,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step199608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199609⟩, True.intro⟩, step199610⟩, True.intro⟩, True.intro⟩, step199611⟩, True.intro⟩, step199612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199613 : Forces 13 101 12 [1,3,0,6,0,5,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289518 : Forces 13 101 13 [1,3,11,6,0,5,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step289519 : Forces 13 101 13 [1,3,11,6,12,5,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step289520 : Forces 13 101 13 [1,3,11,6,0,5,12,10,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step289521 : Forces 13 101 13 [1,3,11,6,0,5,0,10,8,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step199614 : Forces 13 101 12 [1,3,11,6,0,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step289518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289519⟩, True.intro⟩, step289520⟩, True.intro⟩, True.intro⟩, step289521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289522 : Forces 13 101 13 [1,3,0,6,11,5,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289523 : Forces 13 101 13 [1,3,12,6,11,5,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289524 : Forces 13 101 13 [1,3,0,6,11,5,12,10,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step368982 : Forces 13 101 14 [1,3,0,6,11,5,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368983 : Forces 13 101 14 [1,3,13,6,11,5,0,10,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368984 : Forces 13 101 14 [1,3,0,6,11,5,13,10,8,12,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step289525 : Forces 13 101 13 [1,3,0,6,11,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step368982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199615 : Forces 13 101 12 [1,3,0,6,11,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step289522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289524⟩, True.intro⟩, True.intro⟩, step289525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289526 : Forces 13 101 13 [1,3,0,6,0,5,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289527 : Forces 13 101 13 [1,3,12,6,0,5,11,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289528 : Forces 13 101 13 [1,3,0,6,12,5,11,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step289529 : Forces 13 101 13 [1,3,0,6,0,5,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199616 : Forces 13 101 12 [1,3,0,6,0,5,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step289526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289527⟩, True.intro⟩, step289528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199617 : Forces 13 101 12 [1,3,0,6,0,5,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step125474 : Forces 13 101 11 [1,3,0,6,0,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step199613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199614⟩, True.intro⟩, step199615⟩, True.intro⟩, step199616⟩, True.intro⟩, True.intro⟩, step199617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199618 : Forces 13 101 12 [1,3,0,6,0,5,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199619 : Forces 13 101 12 [1,3,11,6,0,5,0,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199620 : Forces 13 101 12 [1,3,0,6,11,5,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289530 : Forces 13 101 13 [1,3,0,6,0,5,11,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289531 : Forces 13 101 13 [1,3,12,6,0,5,11,0,8,10,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step289532 : Forces 13 101 13 [1,3,0,6,12,5,11,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step368985 : Forces 13 101 14 [1,3,0,6,0,5,11,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368986 : Forces 13 101 14 [1,3,13,6,0,5,11,12,8,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step368987 : Forces 13 101 14 [1,3,0,6,13,5,11,12,8,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step289533 : Forces 13 101 13 [1,3,0,6,0,5,11,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step368985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368986⟩, True.intro⟩, step368987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199621 : Forces 13 101 12 [1,3,0,6,0,5,11,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step289530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289531⟩, True.intro⟩, step289532⟩, True.intro⟩, True.intro⟩, step289533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199622 : Forces 13 101 12 [1,3,0,6,0,5,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125475 : Forces 13 101 11 [1,3,0,6,0,5,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step199618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199619⟩, True.intro⟩, step199620⟩, True.intro⟩, step199621⟩, step199622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68680 : Forces 13 101 10 [1,3,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step125470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125471⟩, True.intro⟩, step125472⟩, True.intro⟩, step125473⟩, step125474⟩, True.intro⟩, step125475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32244 : Forces 13 101 9 [1,3,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68680
  decide +kernel

theorem step125476 : Forces 13 101 11 [1,3,0,6,0,5,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125477 : Forces 13 101 11 [1,3,10,6,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 5 [(1,p 0x154cf1ce61a2948),(2,p 0x1344739c294a)] ?_
  decide +kernel

theorem step125478 : Forces 13 101 11 [1,3,0,6,10,5,0,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step125479 : Forces 13 101 11 [1,3,0,6,0,5,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step199623 : Forces 13 101 12 [1,3,0,6,0,5,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199624 : Forces 13 101 12 [1,3,11,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step199625 : Forces 13 101 12 [1,3,0,6,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step289534 : Forces 13 101 13 [1,3,0,6,0,5,11,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289535 : Forces 13 101 13 [1,3,12,6,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289536 : Forces 13 101 13 [1,3,0,6,12,5,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step368988 : Forces 13 101 14 [1,3,0,6,0,5,11,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368989 : Forces 13 101 14 [1,3,13,6,0,5,11,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368990 : Forces 13 101 14 [1,3,0,6,13,5,11,10,12,8,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step289537 : Forces 13 101 13 [1,3,0,6,0,5,11,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step368988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368989⟩, True.intro⟩, step368990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199626 : Forces 13 101 12 [1,3,0,6,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step289534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289535⟩, True.intro⟩, step289536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289538 : Forces 13 101 13 [1,3,0,6,0,5,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289539 : Forces 13 101 13 [1,3,12,6,0,5,0,10,11,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289540 : Forces 13 101 13 [1,3,0,6,12,5,0,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289541 : Forces 13 101 13 [1,3,0,6,0,5,12,10,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step199627 : Forces 13 101 12 [1,3,0,6,0,5,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step289538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289539⟩, True.intro⟩, step289540⟩, True.intro⟩, step289541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125480 : Forces 13 101 11 [1,3,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step199623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199624⟩, True.intro⟩, step199625⟩, True.intro⟩, step199626⟩, True.intro⟩, step199627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199628 : Forces 13 101 12 [1,3,0,6,0,5,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199629 : Forces 13 101 12 [1,3,11,6,0,5,0,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step199630 : Forces 13 101 12 [1,3,0,6,11,5,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step289542 : Forces 13 101 13 [1,3,0,6,0,5,11,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289543 : Forces 13 101 13 [1,3,12,6,0,5,11,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289544 : Forces 13 101 13 [1,3,0,6,12,5,11,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step368991 : Forces 13 101 14 [1,3,0,6,0,5,11,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368992 : Forces 13 101 14 [1,3,13,6,0,5,11,12,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368993 : Forces 13 101 14 [1,3,0,6,13,5,11,12,10,8,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step289545 : Forces 13 101 13 [1,3,0,6,0,5,11,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step368991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368992⟩, True.intro⟩, step368993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199631 : Forces 13 101 12 [1,3,0,6,0,5,11,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step289542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289543⟩, True.intro⟩, step289544⟩, True.intro⟩, True.intro⟩, step289545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289546 : Forces 13 101 13 [1,3,0,6,0,5,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289547 : Forces 13 101 13 [1,3,12,6,0,5,0,11,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289548 : Forces 13 101 13 [1,3,0,6,12,5,0,11,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289549 : Forces 13 101 13 [1,3,0,6,0,5,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step199632 : Forces 13 101 12 [1,3,0,6,0,5,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step289546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289547⟩, True.intro⟩, step289548⟩, True.intro⟩, step289549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125481 : Forces 13 101 11 [1,3,0,6,0,5,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step199628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199629⟩, True.intro⟩, step199630⟩, True.intro⟩, step199631⟩, step199632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68681 : Forces 13 101 10 [1,3,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step125476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125477⟩, True.intro⟩, step125478⟩, True.intro⟩, step125479⟩, step125480⟩, step125481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32245 : Forces 13 101 9 [1,3,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68681
  decide +kernel

theorem step14458 : Forces 13 101 8 [1,3,0,6,0,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step32239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32240⟩, True.intro⟩, step32241⟩, True.intro⟩, step32242⟩, step32243⟩, step32244⟩, step32245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14459 : Forces 13 101 8 [1,3,0,0,6,5,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step14460 : Forces 13 101 8 [1,3,7,0,6,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step14461 : Forces 13 101 8 [1,3,0,7,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101
