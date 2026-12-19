import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32015 : Forces 14 118 11 [1,3,0,9,8,6,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c834518828c2),(2,p 0x6db5554c839839ca24418820c2),(2,p 0x36aa69a239cc1c318818c2)] ?_
  decide +kernel

theorem step32016 : Forces 14 118 11 [1,3,10,9,8,6,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step32017 : Forces 14 118 11 [1,3,0,9,8,6,10,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6d72907128308414420834618830c2),(834,p 0x32aa64210)] ?_
  decide +kernel

theorem step59454 : Forces 14 118 12 [1,3,0,9,8,6,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59455 : Forces 14 118 12 [1,3,11,9,8,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59456 : Forces 14 118 12 [1,3,0,9,8,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step59457 : Forces 14 118 12 [1,3,0,9,8,6,0,10,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step59458 : Forces 14 118 12 [1,3,0,9,8,6,0,10,0,11,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cb4a0a92730839441c834618830c2),(834,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step102114 : Forces 14 118 13 [1,3,0,9,8,6,0,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102115 : Forces 14 118 13 [1,3,12,9,8,6,0,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102116 : Forces 14 118 13 [1,3,0,9,8,6,12,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step102117 : Forces 14 118 13 [1,3,0,9,8,6,0,10,12,0,11,5,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step102118 : Forces 14 118 13 [1,3,0,9,8,6,0,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 9 11 23 ?_
  decide +kernel

theorem step59459 : Forces 14 118 12 [1,3,0,9,8,6,0,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step102114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102116⟩, True.intro⟩, step102117⟩, step102118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32018 : Forces 14 118 11 [1,3,0,9,8,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59456⟩, True.intro⟩, step59457⟩, step59458⟩, step59459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32019 : Forces 14 118 11 [1,3,0,9,8,6,0,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0x6db354936a92730939441c834618830c2),(228,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step59460 : Forces 14 118 12 [1,3,0,9,8,6,0,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step59461 : Forces 14 118 12 [1,3,11,9,8,6,0,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59462 : Forces 14 118 12 [1,3,0,9,8,6,11,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step59463 : Forces 14 118 12 [1,3,0,9,8,6,0,11,0,10,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cb4a0a92730839441c834618830c2),(834,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step59464 : Forces 14 118 12 [1,3,0,9,8,6,0,0,11,10,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad4356936a94730939441c834618830c2),(625,p 0x366ad435692ea92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step102119 : Forces 14 118 13 [1,3,0,9,8,6,0,0,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdaea92730839439c834518828c2),(2,p 0x5554c839839ca24418820c2),(2,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step102120 : Forces 14 118 13 [1,3,12,9,8,6,0,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102121 : Forces 14 118 13 [1,3,0,9,8,6,12,0,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142405 : Forces 14 118 14 [1,3,0,9,8,6,0,12,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142406 : Forces 14 118 14 [1,3,13,9,8,6,0,12,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142407 : Forces 14 118 14 [1,3,0,9,8,6,13,12,0,10,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step142408 : Forces 14 118 14 [1,3,0,9,8,6,0,12,13,10,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step102122 : Forces 14 118 13 [1,3,0,9,8,6,0,12,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step142405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142407⟩, True.intro⟩, step142408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142409 : Forces 14 118 14 [1,3,0,9,8,6,0,0,12,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142410 : Forces 14 118 14 [1,3,13,9,8,6,0,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142411 : Forces 14 118 14 [1,3,0,9,8,6,13,0,12,10,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xa928388418420a2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step142412 : Forces 14 118 14 [1,3,0,9,8,6,0,13,12,10,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102123 : Forces 14 118 13 [1,3,0,9,8,6,0,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step142409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142411⟩, step142412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59465 : Forces 14 118 12 [1,3,0,9,8,6,0,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step102119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102121⟩, step102122⟩, step102123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32020 : Forces 14 118 11 [1,3,0,9,8,6,0,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59462⟩, step59463⟩, step59464⟩, True.intro⟩, step59465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32021 : Forces 14 118 11 [1,3,0,9,8,6,0,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17378 : Forces 14 118 10 [1,3,0,9,8,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32017⟩, step32018⟩, step32019⟩, step32020⟩, step32021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32022 : Forces 14 118 11 [1,3,0,0,8,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step32023 : Forces 14 118 11 [1,3,10,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step59466 : Forces 14 118 12 [1,3,0,10,8,6,9,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step59467 : Forces 14 118 12 [1,3,11,10,8,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step59468 : Forces 14 118 12 [1,3,0,10,8,6,9,11,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step59469 : Forces 14 118 12 [1,3,0,10,8,6,9,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x36d9aa4972907128309414420834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step59470 : Forces 14 118 12 [1,3,0,10,8,6,9,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(577,p 0x366ad46d52907128308414420834618830c2),(192,p 0x1b356a36a928389418420a34518828c2),(193,p 0xd9ab5154c841c420c24418820c2),(1923,p 0x2d6b264210)] ?_
  decide +kernel

theorem step59471 : Forces 14 118 12 [1,3,0,10,8,6,9,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32024 : Forces 14 118 11 [1,3,0,10,8,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59468⟩, step59469⟩, step59470⟩, step59471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59472 : Forces 14 118 12 [1,3,0,0,8,6,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59473 : Forces 14 118 12 [1,3,11,0,8,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step59474 : Forces 14 118 12 [1,3,0,11,8,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step102124 : Forces 14 118 13 [1,3,0,0,8,6,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102125 : Forces 14 118 13 [1,3,12,0,8,6,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102126 : Forces 14 118 13 [1,3,0,12,8,6,9,10,11,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step102127 : Forces 14 118 13 [1,3,0,0,8,6,9,10,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102128 : Forces 14 118 13 [1,3,0,0,8,6,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59475 : Forces 14 118 12 [1,3,0,0,8,6,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102125⟩, step102126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102127⟩, step102128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102129 : Forces 14 118 13 [1,3,0,0,8,6,9,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102130 : Forces 14 118 13 [1,3,12,0,8,6,9,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102131 : Forces 14 118 13 [1,3,0,12,8,6,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(476,p 0xd9ab51b2d2814938a4984a4a34618830c2),(476,p 0x366ad454a4a04a4e24418820c2),(477,p 0x1b316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step102132 : Forces 14 118 13 [1,3,0,0,8,6,9,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102133 : Forces 14 118 13 [1,3,0,0,8,6,9,10,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59476 : Forces 14 118 12 [1,3,0,0,8,6,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102130⟩, step102131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102132⟩, True.intro⟩, step102133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59477 : Forces 14 118 12 [1,3,0,0,8,6,9,10,0,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea92940d1c318818c2)] ?_
  decide +kernel

theorem step32025 : Forces 14 118 11 [1,3,0,0,8,6,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59473⟩, step59474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59475⟩, step59476⟩, step59477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59478 : Forces 14 118 12 [1,3,0,0,8,6,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59479 : Forces 14 118 12 [1,3,11,0,8,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step102134 : Forces 14 118 13 [1,3,0,11,8,6,9,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102135 : Forces 14 118 13 [1,3,12,11,8,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102136 : Forces 14 118 13 [1,3,0,11,8,6,9,12,10,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142413 : Forces 14 118 14 [1,3,0,11,8,6,9,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142414 : Forces 14 118 14 [1,3,13,11,8,6,9,0,10,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142415 : Forces 14 118 14 [1,3,0,11,8,6,9,13,10,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142416 : Forces 14 118 14 [1,3,0,11,8,6,9,0,10,12,13,5,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step102137 : Forces 14 118 13 [1,3,0,11,8,6,9,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142415⟩, True.intro⟩, True.intro⟩, step142416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102138 : Forces 14 118 13 [1,3,0,11,8,6,9,0,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59480 : Forces 14 118 12 [1,3,0,11,8,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102136⟩, True.intro⟩, step102137⟩, step102138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102139 : Forces 14 118 13 [1,3,0,0,8,6,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102140 : Forces 14 118 13 [1,3,12,0,8,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102141 : Forces 14 118 13 [1,3,0,12,8,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142417 : Forces 14 118 14 [1,3,0,0,8,6,9,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142418 : Forces 14 118 14 [1,3,13,0,8,6,9,11,10,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a088e41862083102),(5,p 0xc5ac2108)] ?_
  decide +kernel

theorem step142419 : Forces 14 118 14 [1,3,0,13,8,6,9,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142420 : Forces 14 118 14 [1,3,0,0,8,6,9,11,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102142 : Forces 14 118 13 [1,3,0,0,8,6,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142418⟩, step142419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102143 : Forces 14 118 13 [1,3,0,0,8,6,9,11,10,0,12,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step59481 : Forces 14 118 12 [1,3,0,0,8,6,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102140⟩, step102141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102142⟩, step102143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102144 : Forces 14 118 13 [1,3,0,0,8,6,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102145 : Forces 14 118 13 [1,3,12,0,8,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142421 : Forces 14 118 14 [1,3,0,12,8,6,9,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142422 : Forces 14 118 14 [1,3,13,12,8,6,9,0,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142423 : Forces 14 118 14 [1,3,0,12,8,6,9,13,10,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142424 : Forces 14 118 14 [1,3,0,12,8,6,9,0,10,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102146 : Forces 14 118 13 [1,3,0,12,8,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142423⟩, True.intro⟩, True.intro⟩, step142424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102147 : Forces 14 118 13 [1,3,0,0,8,6,9,12,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102148 : Forces 14 118 13 [1,3,0,0,8,6,9,0,10,11,12,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59482 : Forces 14 118 12 [1,3,0,0,8,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102145⟩, step102146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102147⟩, True.intro⟩, True.intro⟩, step102148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102149 : Forces 14 118 13 [1,3,0,0,8,6,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step102150 : Forces 14 118 13 [1,3,12,0,8,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step142425 : Forces 14 118 14 [1,3,0,12,8,6,9,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142426 : Forces 14 118 14 [1,3,13,12,8,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142427 : Forces 14 118 14 [1,3,0,12,8,6,9,13,10,0,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142428 : Forces 14 118 14 [1,3,0,12,8,6,9,0,10,13,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102151 : Forces 14 118 13 [1,3,0,12,8,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142427⟩, True.intro⟩, step142428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102152 : Forces 14 118 13 [1,3,0,0,8,6,9,12,10,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step102153 : Forces 14 118 13 [1,3,0,0,8,6,9,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59483 : Forces 14 118 12 [1,3,0,0,8,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step102149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102150⟩, step102151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102152⟩, True.intro⟩, step102153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32026 : Forces 14 118 11 [1,3,0,0,8,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59479⟩, step59480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59481⟩, True.intro⟩, step59482⟩, step59483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59484 : Forces 14 118 12 [1,3,0,0,8,6,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step59485 : Forces 14 118 12 [1,3,11,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step102154 : Forces 14 118 13 [1,3,0,11,8,6,9,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102155 : Forces 14 118 13 [1,3,12,11,8,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142429 : Forces 14 118 14 [1,3,0,11,8,6,9,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142430 : Forces 14 118 14 [1,3,13,11,8,6,9,12,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step142431 : Forces 14 118 14 [1,3,0,11,8,6,9,12,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step142432 : Forces 14 118 14 [1,3,0,11,8,6,9,12,0,10,13,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step102156 : Forces 14 118 13 [1,3,0,11,8,6,9,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142431⟩, True.intro⟩, step142432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142433 : Forces 14 118 14 [1,3,0,11,8,6,9,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142434 : Forces 14 118 14 [1,3,13,11,8,6,9,0,12,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142435 : Forces 14 118 14 [1,3,0,11,8,6,9,13,12,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142436 : Forces 14 118 14 [1,3,0,11,8,6,9,0,12,10,13,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step102157 : Forces 14 118 13 [1,3,0,11,8,6,9,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142435⟩, True.intro⟩, True.intro⟩, step142436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102158 : Forces 14 118 13 [1,3,0,11,8,6,9,0,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59486 : Forces 14 118 12 [1,3,0,11,8,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102156⟩, step102157⟩, True.intro⟩, step102158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102159 : Forces 14 118 13 [1,3,0,0,8,6,9,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102160 : Forces 14 118 13 [1,3,12,0,8,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102161 : Forces 14 118 13 [1,3,0,12,8,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step102162 : Forces 14 118 13 [1,3,0,0,8,6,9,11,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step102163 : Forces 14 118 13 [1,3,0,0,8,6,9,11,0,10,12,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step59487 : Forces 14 118 12 [1,3,0,0,8,6,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102160⟩, step102161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102162⟩, True.intro⟩, step102163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102164 : Forces 14 118 13 [1,3,0,0,8,6,9,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102165 : Forces 14 118 13 [1,3,12,0,8,6,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142437 : Forces 14 118 14 [1,3,0,12,8,6,9,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142438 : Forces 14 118 14 [1,3,13,12,8,6,9,0,11,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142439 : Forces 14 118 14 [1,3,0,12,8,6,9,13,11,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142440 : Forces 14 118 14 [1,3,0,12,8,6,9,0,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102166 : Forces 14 118 13 [1,3,0,12,8,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142439⟩, True.intro⟩, True.intro⟩, step142440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102167 : Forces 14 118 13 [1,3,0,0,8,6,9,12,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102168 : Forces 14 118 13 [1,3,0,0,8,6,9,0,11,10,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step59488 : Forces 14 118 12 [1,3,0,0,8,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102165⟩, step102166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102167⟩, True.intro⟩, True.intro⟩, step102168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59489 : Forces 14 118 12 [1,3,0,0,8,6,9,0,0,10,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32027 : Forces 14 118 11 [1,3,0,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59485⟩, step59486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59487⟩, step59488⟩, True.intro⟩, step59489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32028 : Forces 14 118 11 [1,3,0,0,8,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17379 : Forces 14 118 10 [1,3,0,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32023⟩, step32024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32025⟩, step32026⟩, step32027⟩, step32028⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
