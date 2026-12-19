import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32197 : Forces 14 118 11 [1,3,0,0,9,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step32198 : Forces 14 118 11 [1,3,10,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b59344739c2108)] ?_
  decide +kernel

theorem step60078 : Forces 14 118 12 [1,3,0,10,9,6,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step60079 : Forces 14 118 12 [1,3,11,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103435 : Forces 14 118 13 [1,3,0,10,9,6,11,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103436 : Forces 14 118 13 [1,3,12,10,9,6,11,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step143619 : Forces 14 118 14 [1,3,0,10,9,6,11,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143620 : Forces 14 118 14 [1,3,13,10,9,6,11,12,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step143621 : Forces 14 118 14 [1,3,0,10,9,6,11,12,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step143622 : Forces 14 118 14 [1,3,0,10,9,6,11,12,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step103437 : Forces 14 118 13 [1,3,0,10,9,6,11,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143621⟩, True.intro⟩, step143622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143623 : Forces 14 118 14 [1,3,0,10,9,6,11,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143624 : Forces 14 118 14 [1,3,13,10,9,6,11,0,12,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143625 : Forces 14 118 14 [1,3,0,10,9,6,11,13,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step143626 : Forces 14 118 14 [1,3,0,10,9,6,11,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103438 : Forces 14 118 13 [1,3,0,10,9,6,11,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143625⟩, True.intro⟩, True.intro⟩, step143626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103439 : Forces 14 118 13 [1,3,0,10,9,6,11,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60080 : Forces 14 118 12 [1,3,0,10,9,6,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103437⟩, step103438⟩, True.intro⟩, step103439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103440 : Forces 14 118 13 [1,3,0,10,9,6,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103441 : Forces 14 118 13 [1,3,12,10,9,6,0,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143627 : Forces 14 118 14 [1,3,0,10,9,6,12,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143628 : Forces 14 118 14 [1,3,13,10,9,6,12,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step143629 : Forces 14 118 14 [1,3,0,10,9,6,12,11,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143630 : Forces 14 118 14 [1,3,0,10,9,6,12,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103442 : Forces 14 118 13 [1,3,0,10,9,6,12,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143629⟩, True.intro⟩, step143630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103443 : Forces 14 118 13 [1,3,0,10,9,6,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103444 : Forces 14 118 13 [1,3,0,10,9,6,0,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60081 : Forces 14 118 12 [1,3,0,10,9,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103442⟩, True.intro⟩, step103443⟩, True.intro⟩, step103444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60082 : Forces 14 118 12 [1,3,0,10,9,6,0,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step60083 : Forces 14 118 12 [1,3,0,10,9,6,0,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32199 : Forces 14 118 11 [1,3,0,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60080⟩, step60081⟩, step60082⟩, True.intro⟩, step60083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60084 : Forces 14 118 12 [1,3,0,0,9,6,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step60085 : Forces 14 118 12 [1,3,11,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103445 : Forces 14 118 13 [1,3,0,11,9,6,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103446 : Forces 14 118 13 [1,3,12,11,9,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143631 : Forces 14 118 14 [1,3,0,11,9,6,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143632 : Forces 14 118 14 [1,3,13,11,9,6,10,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step143633 : Forces 14 118 14 [1,3,0,11,9,6,10,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step143634 : Forces 14 118 14 [1,3,0,11,9,6,10,12,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103447 : Forces 14 118 13 [1,3,0,11,9,6,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143633⟩, True.intro⟩, step143634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103448 : Forces 14 118 13 [1,3,0,11,9,6,10,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103449 : Forces 14 118 13 [1,3,0,11,9,6,10,0,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step60086 : Forces 14 118 12 [1,3,0,11,9,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103447⟩, step103448⟩, True.intro⟩, step103449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103450 : Forces 14 118 13 [1,3,0,0,9,6,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103451 : Forces 14 118 13 [1,3,12,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103452 : Forces 14 118 13 [1,3,0,12,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143635 : Forces 14 118 14 [1,3,0,0,9,6,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143636 : Forces 14 118 14 [1,3,13,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143637 : Forces 14 118 14 [1,3,0,13,9,6,10,11,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143638 : Forces 14 118 14 [1,3,0,0,9,6,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103453 : Forces 14 118 13 [1,3,0,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143636⟩, step143637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103454 : Forces 14 118 13 [1,3,0,0,9,6,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60087 : Forces 14 118 12 [1,3,0,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103451⟩, step103452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103453⟩, True.intro⟩, step103454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103455 : Forces 14 118 13 [1,3,0,0,9,6,10,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103456 : Forces 14 118 13 [1,3,12,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143639 : Forces 14 118 14 [1,3,0,12,9,6,10,0,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143640 : Forces 14 118 14 [1,3,13,12,9,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143641 : Forces 14 118 14 [1,3,0,12,9,6,10,13,11,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143642 : Forces 14 118 14 [1,3,0,12,9,6,10,0,11,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step103457 : Forces 14 118 13 [1,3,0,12,9,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143641⟩, True.intro⟩, True.intro⟩, step143642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143643 : Forces 14 118 14 [1,3,0,0,9,6,10,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143644 : Forces 14 118 14 [1,3,13,0,9,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143645 : Forces 14 118 14 [1,3,0,13,9,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143646 : Forces 14 118 14 [1,3,0,0,9,6,10,12,11,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step103458 : Forces 14 118 13 [1,3,0,0,9,6,10,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143644⟩, step143645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103459 : Forces 14 118 13 [1,3,0,0,9,6,10,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60088 : Forces 14 118 12 [1,3,0,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103456⟩, step103457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103458⟩, True.intro⟩, True.intro⟩, step103459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60089 : Forces 14 118 12 [1,3,0,0,9,6,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32200 : Forces 14 118 11 [1,3,0,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60085⟩, step60086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60087⟩, step60088⟩, True.intro⟩, step60089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60090 : Forces 14 118 12 [1,3,0,0,9,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step60091 : Forces 14 118 12 [1,3,11,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103460 : Forces 14 118 13 [1,3,0,11,9,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103461 : Forces 14 118 13 [1,3,12,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143647 : Forces 14 118 14 [1,3,0,11,9,6,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143648 : Forces 14 118 14 [1,3,13,11,9,6,12,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step143649 : Forces 14 118 14 [1,3,0,11,9,6,12,10,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143650 : Forces 14 118 14 [1,3,0,11,9,6,12,10,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103462 : Forces 14 118 13 [1,3,0,11,9,6,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143649⟩, True.intro⟩, step143650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103463 : Forces 14 118 13 [1,3,0,11,9,6,0,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103464 : Forces 14 118 13 [1,3,0,11,9,6,0,10,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step60092 : Forces 14 118 12 [1,3,0,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103462⟩, True.intro⟩, step103463⟩, True.intro⟩, step103464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103465 : Forces 14 118 13 [1,3,0,0,9,6,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103466 : Forces 14 118 13 [1,3,12,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103467 : Forces 14 118 13 [1,3,0,12,9,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143651 : Forces 14 118 14 [1,3,0,0,9,6,11,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143652 : Forces 14 118 14 [1,3,13,0,9,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143653 : Forces 14 118 14 [1,3,0,13,9,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step143654 : Forces 14 118 14 [1,3,0,0,9,6,11,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103468 : Forces 14 118 13 [1,3,0,0,9,6,11,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143652⟩, step143653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103469 : Forces 14 118 13 [1,3,0,0,9,6,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60093 : Forces 14 118 12 [1,3,0,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103466⟩, step103467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103468⟩, True.intro⟩, step103469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103470 : Forces 14 118 13 [1,3,0,0,9,6,0,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103471 : Forces 14 118 13 [1,3,12,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103472 : Forces 14 118 13 [1,3,0,12,9,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143655 : Forces 14 118 14 [1,3,0,0,9,6,12,10,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step166046 : Forces 14 118 15 [1,3,13,0,9,6,12,10,11,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166047 : Forces 14 118 15 [1,3,13,14,9,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step166048 : Forces 14 118 15 [1,3,13,0,9,6,12,10,11,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step143656 : Forces 14 118 14 [1,3,13,0,9,6,12,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step166046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143657 : Forces 14 118 14 [1,3,0,13,9,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143658 : Forces 14 118 14 [1,3,0,0,9,6,12,10,11,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103473 : Forces 14 118 13 [1,3,0,0,9,6,12,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143656⟩, step143657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103474 : Forces 14 118 13 [1,3,0,0,9,6,0,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60094 : Forces 14 118 12 [1,3,0,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103471⟩, step103472⟩, True.intro⟩, True.intro⟩, step103473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103475 : Forces 14 118 13 [1,3,0,0,9,6,0,10,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step103476 : Forces 14 118 13 [1,3,12,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step143659 : Forces 14 118 14 [1,3,0,12,9,6,0,10,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143660 : Forces 14 118 14 [1,3,13,12,9,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143661 : Forces 14 118 14 [1,3,0,12,9,6,13,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step143662 : Forces 14 118 14 [1,3,0,12,9,6,0,10,13,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step103477 : Forces 14 118 13 [1,3,0,12,9,6,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step143659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143661⟩, True.intro⟩, step143662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103478 : Forces 14 118 13 [1,3,0,0,9,6,12,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103479 : Forces 14 118 13 [1,3,0,0,9,6,0,10,12,8,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step60095 : Forces 14 118 12 [1,3,0,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step103475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103476⟩, step103477⟩, True.intro⟩, True.intro⟩, step103478⟩, True.intro⟩, step103479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32201 : Forces 14 118 11 [1,3,0,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60091⟩, step60092⟩, True.intro⟩, True.intro⟩, step60093⟩, True.intro⟩, step60094⟩, True.intro⟩, step60095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60096 : Forces 14 118 12 [1,3,0,0,9,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step60097 : Forces 14 118 12 [1,3,11,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103480 : Forces 14 118 13 [1,3,0,11,9,6,0,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103481 : Forces 14 118 13 [1,3,12,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103482 : Forces 14 118 13 [1,3,0,11,9,6,12,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103483 : Forces 14 118 13 [1,3,0,11,9,6,0,12,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103484 : Forces 14 118 13 [1,3,0,11,9,6,0,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step60098 : Forces 14 118 12 [1,3,0,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103482⟩, step103483⟩, True.intro⟩, True.intro⟩, step103484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103485 : Forces 14 118 13 [1,3,0,0,9,6,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103486 : Forces 14 118 13 [1,3,12,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143663 : Forces 14 118 14 [1,3,0,12,9,6,11,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143664 : Forces 14 118 14 [1,3,13,12,9,6,11,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143665 : Forces 14 118 14 [1,3,0,12,9,6,11,13,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143666 : Forces 14 118 14 [1,3,0,12,9,6,11,0,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103487 : Forces 14 118 13 [1,3,0,12,9,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143665⟩, True.intro⟩, True.intro⟩, step143666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143667 : Forces 14 118 14 [1,3,0,0,9,6,11,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143668 : Forces 14 118 14 [1,3,13,0,9,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143669 : Forces 14 118 14 [1,3,0,13,9,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step143670 : Forces 14 118 14 [1,3,0,0,9,6,11,12,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103488 : Forces 14 118 13 [1,3,0,0,9,6,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143668⟩, step143669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103489 : Forces 14 118 13 [1,3,0,0,9,6,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60099 : Forces 14 118 12 [1,3,0,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103486⟩, step103487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103488⟩, True.intro⟩, True.intro⟩, step103489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103490 : Forces 14 118 13 [1,3,0,0,9,6,0,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103491 : Forces 14 118 13 [1,3,12,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103492 : Forces 14 118 13 [1,3,0,12,9,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103493 : Forces 14 118 13 [1,3,0,0,9,6,12,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103494 : Forces 14 118 13 [1,3,0,0,9,6,0,11,10,8,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step60100 : Forces 14 118 12 [1,3,0,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103491⟩, step103492⟩, True.intro⟩, True.intro⟩, step103493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60101 : Forces 14 118 12 [1,3,0,0,9,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32202 : Forces 14 118 11 [1,3,0,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step60096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60097⟩, step60098⟩, True.intro⟩, True.intro⟩, step60099⟩, step60100⟩, True.intro⟩, True.intro⟩, step60101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32203 : Forces 14 118 11 [1,3,0,0,9,6,0,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17411 : Forces 14 118 10 [1,3,0,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32198⟩, step32199⟩, True.intro⟩, True.intro⟩, step32200⟩, step32201⟩, step32202⟩, True.intro⟩, step32203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32204 : Forces 14 118 11 [1,3,0,0,0,6,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step32205 : Forces 14 118 11 [1,3,10,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step60102 : Forces 14 118 12 [1,3,0,10,0,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60103 : Forces 14 118 12 [1,3,11,10,0,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103495 : Forces 14 118 13 [1,3,0,10,11,6,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103496 : Forces 14 118 13 [1,3,12,10,11,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103497 : Forces 14 118 13 [1,3,0,10,11,6,9,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143671 : Forces 14 118 14 [1,3,0,10,11,6,9,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143672 : Forces 14 118 14 [1,3,13,10,11,6,9,0,12,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step166049 : Forces 14 118 15 [1,3,0,10,11,6,9,13,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166050 : Forces 14 118 15 [1,3,14,10,11,6,9,13,12,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step166051 : Forces 14 118 15 [1,3,0,10,11,6,9,13,12,8,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step143673 : Forces 14 118 14 [1,3,0,10,11,6,9,13,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143674 : Forces 14 118 14 [1,3,0,10,11,6,9,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103498 : Forces 14 118 13 [1,3,0,10,11,6,9,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143673⟩, True.intro⟩, True.intro⟩, step143674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103499 : Forces 14 118 13 [1,3,0,10,11,6,9,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60104 : Forces 14 118 12 [1,3,0,10,11,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103497⟩, step103498⟩, True.intro⟩, step103499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103500 : Forces 14 118 13 [1,3,0,10,0,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103501 : Forces 14 118 13 [1,3,12,10,0,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step143675 : Forces 14 118 14 [1,3,0,10,12,6,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143676 : Forces 14 118 14 [1,3,13,10,12,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step166052 : Forces 14 118 15 [1,3,0,10,12,6,9,11,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166053 : Forces 14 118 15 [1,3,14,10,12,6,9,11,13,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step166054 : Forces 14 118 15 [1,3,0,10,12,6,9,11,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step143677 : Forces 14 118 14 [1,3,0,10,12,6,9,11,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step166052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143678 : Forces 14 118 14 [1,3,0,10,12,6,9,11,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103502 : Forces 14 118 13 [1,3,0,10,12,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143677⟩, True.intro⟩, step143678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103503 : Forces 14 118 13 [1,3,0,10,0,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103504 : Forces 14 118 13 [1,3,0,10,0,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step60105 : Forces 14 118 12 [1,3,0,10,0,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103501⟩, True.intro⟩, step103502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103503⟩, True.intro⟩, step103504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103505 : Forces 14 118 13 [1,3,0,10,0,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103506 : Forces 14 118 13 [1,3,12,10,0,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143679 : Forces 14 118 14 [1,3,0,10,12,6,9,0,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143680 : Forces 14 118 14 [1,3,13,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step143681 : Forces 14 118 14 [1,3,0,10,12,6,9,13,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143682 : Forces 14 118 14 [1,3,0,10,12,6,9,0,11,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103507 : Forces 14 118 13 [1,3,0,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143681⟩, True.intro⟩, True.intro⟩, step143682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143683 : Forces 14 118 14 [1,3,0,10,0,6,9,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143684 : Forces 14 118 14 [1,3,13,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step143685 : Forces 14 118 14 [1,3,0,10,13,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143686 : Forces 14 118 14 [1,3,0,10,0,6,9,12,11,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103508 : Forces 14 118 13 [1,3,0,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143684⟩, True.intro⟩, step143685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103509 : Forces 14 118 13 [1,3,0,10,0,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60106 : Forces 14 118 12 [1,3,0,10,0,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103506⟩, True.intro⟩, step103507⟩, True.intro⟩, True.intro⟩, step103508⟩, True.intro⟩, True.intro⟩, step103509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60107 : Forces 14 118 12 [1,3,0,10,0,6,9,0,0,8,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step32206 : Forces 14 118 11 [1,3,0,10,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60103⟩, True.intro⟩, step60104⟩, True.intro⟩, True.intro⟩, step60105⟩, step60106⟩, True.intro⟩, step60107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60108 : Forces 14 118 12 [1,3,0,0,10,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step60109 : Forces 14 118 12 [1,3,11,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103510 : Forces 14 118 13 [1,3,0,11,10,6,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103511 : Forces 14 118 13 [1,3,12,11,10,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103512 : Forces 14 118 13 [1,3,0,11,10,6,9,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143687 : Forces 14 118 14 [1,3,0,11,10,6,9,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143688 : Forces 14 118 14 [1,3,13,11,10,6,9,0,12,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step143689 : Forces 14 118 14 [1,3,0,11,10,6,9,13,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step143690 : Forces 14 118 14 [1,3,0,11,10,6,9,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103513 : Forces 14 118 13 [1,3,0,11,10,6,9,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143689⟩, True.intro⟩, True.intro⟩, step143690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103514 : Forces 14 118 13 [1,3,0,11,10,6,9,0,0,8,12,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60110 : Forces 14 118 12 [1,3,0,11,10,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103512⟩, step103513⟩, True.intro⟩, step103514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103515 : Forces 14 118 13 [1,3,0,0,10,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103516 : Forces 14 118 13 [1,3,12,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143691 : Forces 14 118 14 [1,3,0,12,10,6,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143692 : Forces 14 118 14 [1,3,13,12,10,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step143693 : Forces 14 118 14 [1,3,0,12,10,6,9,11,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143694 : Forces 14 118 14 [1,3,0,12,10,6,9,11,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103517 : Forces 14 118 13 [1,3,0,12,10,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143693⟩, True.intro⟩, step143694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103518 : Forces 14 118 13 [1,3,0,0,10,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103519 : Forces 14 118 13 [1,3,0,0,10,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step60111 : Forces 14 118 12 [1,3,0,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103516⟩, step103517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103518⟩, True.intro⟩, step103519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103520 : Forces 14 118 13 [1,3,0,0,10,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103521 : Forces 14 118 13 [1,3,12,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143695 : Forces 14 118 14 [1,3,0,12,10,6,9,0,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143696 : Forces 14 118 14 [1,3,13,12,10,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step143697 : Forces 14 118 14 [1,3,0,12,10,6,9,13,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143698 : Forces 14 118 14 [1,3,0,12,10,6,9,0,11,8,13,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step103522 : Forces 14 118 13 [1,3,0,12,10,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143697⟩, True.intro⟩, True.intro⟩, step143698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143699 : Forces 14 118 14 [1,3,0,0,10,6,9,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143700 : Forces 14 118 14 [1,3,13,0,10,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step143701 : Forces 14 118 14 [1,3,0,13,10,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step143702 : Forces 14 118 14 [1,3,0,0,10,6,9,12,11,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103523 : Forces 14 118 13 [1,3,0,0,10,6,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143700⟩, step143701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103524 : Forces 14 118 13 [1,3,0,0,10,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60112 : Forces 14 118 12 [1,3,0,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103521⟩, step103522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103523⟩, True.intro⟩, True.intro⟩, step103524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60113 : Forces 14 118 12 [1,3,0,0,10,6,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32207 : Forces 14 118 11 [1,3,0,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60109⟩, step60110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60111⟩, step60112⟩, True.intro⟩, step60113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60114 : Forces 14 118 12 [1,3,0,0,0,6,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step60115 : Forces 14 118 12 [1,3,11,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103525 : Forces 14 118 13 [1,3,0,11,0,6,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103526 : Forces 14 118 13 [1,3,12,11,0,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143703 : Forces 14 118 14 [1,3,0,11,12,6,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143704 : Forces 14 118 14 [1,3,13,11,12,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step143705 : Forces 14 118 14 [1,3,0,11,12,6,9,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step143706 : Forces 14 118 14 [1,3,0,11,12,6,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103527 : Forces 14 118 13 [1,3,0,11,12,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143705⟩, True.intro⟩, step143706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143707 : Forces 14 118 14 [1,3,0,11,0,6,9,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step166055 : Forces 14 118 15 [1,3,13,11,0,6,9,10,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step166056 : Forces 14 118 15 [1,3,13,11,14,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step166057 : Forces 14 118 15 [1,3,13,11,0,6,9,10,12,8,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step143708 : Forces 14 118 14 [1,3,13,11,0,6,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143709 : Forces 14 118 14 [1,3,0,11,13,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143710 : Forces 14 118 14 [1,3,0,11,0,6,9,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103528 : Forces 14 118 13 [1,3,0,11,0,6,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143708⟩, True.intro⟩, step143709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103529 : Forces 14 118 13 [1,3,0,11,0,6,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step60116 : Forces 14 118 12 [1,3,0,11,0,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103526⟩, True.intro⟩, step103527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103528⟩, True.intro⟩, step103529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103530 : Forces 14 118 13 [1,3,0,0,11,6,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step103531 : Forces 14 118 13 [1,3,12,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143711 : Forces 14 118 14 [1,3,0,12,11,6,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143712 : Forces 14 118 14 [1,3,13,12,11,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step143713 : Forces 14 118 14 [1,3,0,12,11,6,9,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step143714 : Forces 14 118 14 [1,3,0,12,11,6,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step103532 : Forces 14 118 13 [1,3,0,12,11,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143713⟩, True.intro⟩, step143714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143715 : Forces 14 118 14 [1,3,0,0,11,6,9,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143716 : Forces 14 118 14 [1,3,13,0,11,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143717 : Forces 14 118 14 [1,3,0,13,11,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143718 : Forces 14 118 14 [1,3,0,0,11,6,9,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103533 : Forces 14 118 13 [1,3,0,0,11,6,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143716⟩, step143717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103534 : Forces 14 118 13 [1,3,0,0,11,6,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step60117 : Forces 14 118 12 [1,3,0,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103531⟩, step103532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103533⟩, True.intro⟩, step103534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60118 : Forces 14 118 12 [1,3,0,0,0,6,9,10,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step60119 : Forces 14 118 12 [1,3,0,0,0,6,9,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step32208 : Forces 14 118 11 [1,3,0,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60115⟩, step60116⟩, step60117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60118⟩, True.intro⟩, step60119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60120 : Forces 14 118 12 [1,3,0,0,0,6,9,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step60121 : Forces 14 118 12 [1,3,11,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103535 : Forces 14 118 13 [1,3,0,11,0,6,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103536 : Forces 14 118 13 [1,3,12,11,0,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103537 : Forces 14 118 13 [1,3,0,11,12,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step143719 : Forces 14 118 14 [1,3,0,11,0,6,9,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143720 : Forces 14 118 14 [1,3,13,11,0,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step143721 : Forces 14 118 14 [1,3,0,11,13,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143722 : Forces 14 118 14 [1,3,0,11,0,6,9,12,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103538 : Forces 14 118 13 [1,3,0,11,0,6,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143720⟩, True.intro⟩, step143721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103539 : Forces 14 118 13 [1,3,0,11,0,6,9,0,10,8,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60122 : Forces 14 118 12 [1,3,0,11,0,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103536⟩, True.intro⟩, step103537⟩, True.intro⟩, True.intro⟩, step103538⟩, True.intro⟩, True.intro⟩, step103539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103540 : Forces 14 118 13 [1,3,0,0,11,6,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103541 : Forces 14 118 13 [1,3,12,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143723 : Forces 14 118 14 [1,3,0,12,11,6,9,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143724 : Forces 14 118 14 [1,3,13,12,11,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143725 : Forces 14 118 14 [1,3,0,12,11,6,9,13,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step143726 : Forces 14 118 14 [1,3,0,12,11,6,9,0,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103542 : Forces 14 118 13 [1,3,0,12,11,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143725⟩, True.intro⟩, True.intro⟩, step143726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143727 : Forces 14 118 14 [1,3,0,0,11,6,9,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143728 : Forces 14 118 14 [1,3,13,0,11,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143729 : Forces 14 118 14 [1,3,0,13,11,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143730 : Forces 14 118 14 [1,3,0,0,11,6,9,12,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103543 : Forces 14 118 13 [1,3,0,0,11,6,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143728⟩, step143729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103544 : Forces 14 118 13 [1,3,0,0,11,6,9,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60123 : Forces 14 118 12 [1,3,0,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103541⟩, step103542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103543⟩, True.intro⟩, True.intro⟩, step103544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103545 : Forces 14 118 13 [1,3,0,0,0,6,9,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step103546 : Forces 14 118 13 [1,3,12,0,0,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143731 : Forces 14 118 14 [1,3,0,12,0,6,9,11,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143732 : Forces 14 118 14 [1,3,13,12,0,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step143733 : Forces 14 118 14 [1,3,0,12,13,6,9,11,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143734 : Forces 14 118 14 [1,3,0,12,0,6,9,11,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103547 : Forces 14 118 13 [1,3,0,12,0,6,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143732⟩, True.intro⟩, step143733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103548 : Forces 14 118 13 [1,3,0,0,12,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103549 : Forces 14 118 13 [1,3,0,0,0,6,9,11,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step60124 : Forces 14 118 12 [1,3,0,0,0,6,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103546⟩, step103547⟩, step103548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60125 : Forces 14 118 12 [1,3,0,0,0,6,9,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32209 : Forces 14 118 11 [1,3,0,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step60120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60121⟩, step60122⟩, step60123⟩, True.intro⟩, True.intro⟩, step60124⟩, True.intro⟩, True.intro⟩, step60125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32210 : Forces 14 118 11 [1,3,0,0,0,6,9,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17412 : Forces 14 118 10 [1,3,0,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32205⟩, step32206⟩, step32207⟩, True.intro⟩, True.intro⟩, step32208⟩, step32209⟩, True.intro⟩, step32210⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
