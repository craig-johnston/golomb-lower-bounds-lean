import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31742 : Forces 14 118 11 [1,3,0,0,6,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step31743 : Forces 14 118 11 [1,3,10,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step31744 : Forces 14 118 11 [1,3,0,10,6,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(625,p 0x6db6d72907128309414420834618830c2),(208,p 0x6db6d52507128308414420834618830c2),(625,p 0x36aa64210)] ?_
  decide +kernel

theorem step58554 : Forces 14 118 12 [1,3,0,0,6,8,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58555 : Forces 14 118 12 [1,3,11,0,6,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58556 : Forces 14 118 12 [1,3,0,11,6,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100401 : Forces 14 118 13 [1,3,0,0,6,8,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100402 : Forces 14 118 13 [1,3,12,0,6,8,9,10,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step100403 : Forces 14 118 13 [1,3,0,12,6,8,9,10,11,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step100404 : Forces 14 118 13 [1,3,0,0,6,8,9,10,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step100405 : Forces 14 118 13 [1,3,0,0,6,8,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58557 : Forces 14 118 12 [1,3,0,0,6,8,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100402⟩, step100403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100404⟩, step100405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100406 : Forces 14 118 13 [1,3,0,0,6,8,9,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100407 : Forces 14 118 13 [1,3,12,0,6,8,9,10,0,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step141013 : Forces 14 118 14 [1,3,0,12,6,8,9,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141014 : Forces 14 118 14 [1,3,13,12,6,8,9,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141015 : Forces 14 118 14 [1,3,0,12,6,8,9,10,13,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step141016 : Forces 14 118 14 [1,3,0,12,6,8,9,10,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100408 : Forces 14 118 13 [1,3,0,12,6,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step141013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141015⟩, True.intro⟩, step141016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100409 : Forces 14 118 13 [1,3,0,0,6,8,9,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step100410 : Forces 14 118 13 [1,3,0,0,6,8,9,10,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58558 : Forces 14 118 12 [1,3,0,0,6,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100407⟩, step100408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100409⟩, True.intro⟩, step100410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58559 : Forces 14 118 12 [1,3,0,0,6,8,9,10,0,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea92940d1c318818c2)] ?_
  decide +kernel

theorem step31745 : Forces 14 118 11 [1,3,0,0,6,8,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58555⟩, step58556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58557⟩, step58558⟩, step58559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58560 : Forces 14 118 12 [1,3,0,0,6,8,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step58561 : Forces 14 118 12 [1,3,11,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58562 : Forces 14 118 12 [1,3,0,11,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100411 : Forces 14 118 13 [1,3,0,0,6,8,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100412 : Forces 14 118 13 [1,3,12,0,6,8,9,11,10,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x6db354914a40a51c78c41862083102),(1905,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step100413 : Forces 14 118 13 [1,3,0,12,6,8,9,11,10,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step141017 : Forces 14 118 14 [1,3,0,0,6,8,9,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141018 : Forces 14 118 14 [1,3,13,0,6,8,9,11,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141019 : Forces 14 118 14 [1,3,0,13,6,8,9,11,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141020 : Forces 14 118 14 [1,3,0,0,6,8,9,11,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100414 : Forces 14 118 13 [1,3,0,0,6,8,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141018⟩, step141019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100415 : Forces 14 118 13 [1,3,0,0,6,8,9,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58563 : Forces 14 118 12 [1,3,0,0,6,8,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100412⟩, step100413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100414⟩, step100415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100416 : Forces 14 118 13 [1,3,0,0,6,8,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141021 : Forces 14 118 14 [1,3,12,0,6,8,9,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141022 : Forces 14 118 14 [1,3,12,13,6,8,9,0,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step141023 : Forces 14 118 14 [1,3,12,0,6,8,9,13,10,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step141024 : Forces 14 118 14 [1,3,12,0,6,8,9,0,10,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step100417 : Forces 14 118 13 [1,3,12,0,6,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141023⟩, True.intro⟩, True.intro⟩, step141024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141025 : Forces 14 118 14 [1,3,0,12,6,8,9,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step141026 : Forces 14 118 14 [1,3,13,12,6,8,9,0,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141027 : Forces 14 118 14 [1,3,0,12,6,8,9,13,10,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step141028 : Forces 14 118 14 [1,3,0,12,6,8,9,0,10,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100418 : Forces 14 118 13 [1,3,0,12,6,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141027⟩, True.intro⟩, True.intro⟩, step141028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100419 : Forces 14 118 13 [1,3,0,0,6,8,9,12,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100420 : Forces 14 118 13 [1,3,0,0,6,8,9,0,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58564 : Forces 14 118 12 [1,3,0,0,6,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step100416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100417⟩, step100418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100419⟩, True.intro⟩, True.intro⟩, step100420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100421 : Forces 14 118 13 [1,3,0,0,6,8,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step100422 : Forces 14 118 13 [1,3,12,0,6,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100423 : Forces 14 118 13 [1,3,0,12,6,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step141029 : Forces 14 118 14 [1,3,0,0,6,8,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141030 : Forces 14 118 14 [1,3,13,0,6,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175915 : Forces 14 118 16 [1,3,0,13,6,8,9,12,10,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175916 : Forces 14 118 16 [1,3,15,13,6,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175917 : Forces 14 118 16 [1,3,0,13,6,8,9,12,10,15,11,5,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step165516 : Forces 14 118 15 [1,3,0,13,6,8,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step175915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141031 : Forces 14 118 14 [1,3,0,13,6,8,9,12,10,0,11,5,2] [] Required := by
  refine advance 4 6 ?_ step165516
  decide +kernel

theorem step141032 : Forces 14 118 14 [1,3,0,0,6,8,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100424 : Forces 14 118 13 [1,3,0,0,6,8,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step141029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141030⟩, step141031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100425 : Forces 14 118 13 [1,3,0,0,6,8,9,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step58565 : Forces 14 118 12 [1,3,0,0,6,8,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100422⟩, step100423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100424⟩, True.intro⟩, step100425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31746 : Forces 14 118 11 [1,3,0,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58561⟩, step58562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58563⟩, True.intro⟩, step58564⟩, step58565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58566 : Forces 14 118 12 [1,3,0,0,6,8,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step58567 : Forces 14 118 12 [1,3,11,0,6,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58568 : Forces 14 118 12 [1,3,0,11,6,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100426 : Forces 14 118 13 [1,3,0,0,6,8,9,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141033 : Forces 14 118 14 [1,3,12,0,6,8,9,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141034 : Forces 14 118 14 [1,3,12,13,6,8,9,11,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step141035 : Forces 14 118 14 [1,3,12,0,6,8,9,11,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step141036 : Forces 14 118 14 [1,3,12,0,6,8,9,11,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100427 : Forces 14 118 13 [1,3,12,0,6,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141035⟩, True.intro⟩, step141036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141037 : Forces 14 118 14 [1,3,0,12,6,8,9,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141038 : Forces 14 118 14 [1,3,13,12,6,8,9,11,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step141039 : Forces 14 118 14 [1,3,0,12,6,8,9,11,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step141040 : Forces 14 118 14 [1,3,0,12,6,8,9,11,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100428 : Forces 14 118 13 [1,3,0,12,6,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141039⟩, True.intro⟩, step141040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100429 : Forces 14 118 13 [1,3,0,0,6,8,9,11,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step100430 : Forces 14 118 13 [1,3,0,0,6,8,9,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58569 : Forces 14 118 12 [1,3,0,0,6,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100427⟩, step100428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100429⟩, True.intro⟩, step100430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100431 : Forces 14 118 13 [1,3,0,0,6,8,9,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141041 : Forces 14 118 14 [1,3,12,0,6,8,9,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141042 : Forces 14 118 14 [1,3,12,13,6,8,9,0,11,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step186546 : Forces 14 118 19 [1,3,12,0,6,8,9,13,11,10,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186547 : Forces 14 118 19 [1,3,12,18,6,8,9,13,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 34 ?_
  decide +kernel

theorem step186548 : Forces 14 118 19 [1,3,12,0,6,8,9,13,11,10,18,5,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step185430 : Forces 14 118 18 [1,3,12,0,6,8,9,13,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step186546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182100 : Forces 14 118 17 [1,3,12,0,6,8,9,13,11,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step185430
  decide +kernel

theorem step175918 : Forces 14 118 16 [1,3,12,0,6,8,9,13,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182100
  decide +kernel

theorem step165517 : Forces 14 118 15 [1,3,12,0,6,8,9,13,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175918
  decide +kernel

theorem step141043 : Forces 14 118 14 [1,3,12,0,6,8,9,13,11,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165517
  decide +kernel

theorem step141044 : Forces 14 118 14 [1,3,12,0,6,8,9,0,11,10,13,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step100432 : Forces 14 118 13 [1,3,12,0,6,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141043⟩, True.intro⟩, True.intro⟩, step141044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141045 : Forces 14 118 14 [1,3,0,12,6,8,9,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step141046 : Forces 14 118 14 [1,3,13,12,6,8,9,0,11,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step141047 : Forces 14 118 14 [1,3,0,12,6,8,9,13,11,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141048 : Forces 14 118 14 [1,3,0,12,6,8,9,0,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100433 : Forces 14 118 13 [1,3,0,12,6,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141047⟩, True.intro⟩, True.intro⟩, step141048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100434 : Forces 14 118 13 [1,3,0,0,6,8,9,12,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100435 : Forces 14 118 13 [1,3,0,0,6,8,9,0,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step58570 : Forces 14 118 12 [1,3,0,0,6,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step100431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100432⟩, step100433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100434⟩, True.intro⟩, True.intro⟩, step100435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58571 : Forces 14 118 12 [1,3,0,0,6,8,9,0,0,10,11,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step31747 : Forces 14 118 11 [1,3,0,0,6,8,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58567⟩, step58568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58569⟩, step58570⟩, True.intro⟩, step58571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31748 : Forces 14 118 11 [1,3,0,0,6,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17323 : Forces 14 118 10 [1,3,0,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31743⟩, step31744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31745⟩, step31746⟩, step31747⟩, step31748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31749 : Forces 14 118 11 [1,3,0,0,6,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step31750 : Forces 14 118 11 [1,3,10,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step58572 : Forces 14 118 12 [1,3,0,10,6,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step58573 : Forces 14 118 12 [1,3,11,10,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58574 : Forces 14 118 12 [1,3,0,10,6,8,11,9,0,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b6db2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step58575 : Forces 14 118 12 [1,3,0,10,6,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step58576 : Forces 14 118 12 [1,3,0,10,6,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(625,p 0x366ad46cb4a0a92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step58577 : Forces 14 118 12 [1,3,0,10,6,8,0,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31751 : Forces 14 118 11 [1,3,0,10,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58574⟩, True.intro⟩, step58575⟩, step58576⟩, step58577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58578 : Forces 14 118 12 [1,3,0,0,6,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58579 : Forces 14 118 12 [1,3,11,0,6,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58580 : Forces 14 118 12 [1,3,0,11,6,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step100436 : Forces 14 118 13 [1,3,0,0,6,8,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100437 : Forces 14 118 13 [1,3,12,0,6,8,10,9,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step100438 : Forces 14 118 13 [1,3,0,12,6,8,10,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141049 : Forces 14 118 14 [1,3,0,0,6,8,10,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175919 : Forces 14 118 16 [1,3,13,0,6,8,10,9,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175920 : Forces 14 118 16 [1,3,13,15,6,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step175921 : Forces 14 118 16 [1,3,13,0,6,8,10,9,11,12,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165518 : Forces 14 118 15 [1,3,13,0,6,8,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step175919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141050 : Forces 14 118 14 [1,3,13,0,6,8,10,9,11,12,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165518
  decide +kernel

theorem step141051 : Forces 14 118 14 [1,3,0,13,6,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141052 : Forces 14 118 14 [1,3,0,0,6,8,10,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100439 : Forces 14 118 13 [1,3,0,0,6,8,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step141049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141050⟩, step141051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100440 : Forces 14 118 13 [1,3,0,0,6,8,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58581 : Forces 14 118 12 [1,3,0,0,6,8,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100437⟩, step100438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100439⟩, step100440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100441 : Forces 14 118 13 [1,3,0,0,6,8,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141053 : Forces 14 118 14 [1,3,12,0,6,8,10,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141054 : Forces 14 118 14 [1,3,12,13,6,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141055 : Forces 14 118 14 [1,3,12,0,6,8,10,9,13,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step141056 : Forces 14 118 14 [1,3,12,0,6,8,10,9,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100442 : Forces 14 118 13 [1,3,12,0,6,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step141053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141055⟩, True.intro⟩, step141056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100443 : Forces 14 118 13 [1,3,0,12,6,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141057 : Forces 14 118 14 [1,3,0,0,6,8,10,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175922 : Forces 14 118 16 [1,3,13,0,6,8,10,9,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175923 : Forces 14 118 16 [1,3,13,15,6,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step175924 : Forces 14 118 16 [1,3,13,0,6,8,10,9,12,11,15,5,2] [] Required := by
  refine collision 4 8 9 13 33 ?_
  decide +kernel

theorem step165519 : Forces 14 118 15 [1,3,13,0,6,8,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step175922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141058 : Forces 14 118 14 [1,3,13,0,6,8,10,9,12,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165519
  decide +kernel

theorem step141059 : Forces 14 118 14 [1,3,0,13,6,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141060 : Forces 14 118 14 [1,3,0,0,6,8,10,9,12,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100444 : Forces 14 118 13 [1,3,0,0,6,8,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141058⟩, step141059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100445 : Forces 14 118 13 [1,3,0,0,6,8,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58582 : Forces 14 118 12 [1,3,0,0,6,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100442⟩, step100443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100444⟩, True.intro⟩, step100445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58583 : Forces 14 118 12 [1,3,0,0,6,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31752 : Forces 14 118 11 [1,3,0,0,6,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58579⟩, step58580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58581⟩, step58582⟩, step58583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58584 : Forces 14 118 12 [1,3,0,0,6,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step58585 : Forces 14 118 12 [1,3,11,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58586 : Forces 14 118 12 [1,3,0,11,6,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step58587 : Forces 14 118 12 [1,3,0,0,6,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step100446 : Forces 14 118 13 [1,3,0,0,6,8,0,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141061 : Forces 14 118 14 [1,3,12,0,6,8,0,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141062 : Forces 14 118 14 [1,3,12,13,6,8,0,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141063 : Forces 14 118 14 [1,3,12,0,6,8,13,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141064 : Forces 14 118 14 [1,3,12,0,6,8,0,9,10,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step100447 : Forces 14 118 13 [1,3,12,0,6,8,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141062⟩, True.intro⟩, True.intro⟩, step141063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100448 : Forces 14 118 13 [1,3,0,12,6,8,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100449 : Forces 14 118 13 [1,3,0,0,6,8,12,9,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100450 : Forces 14 118 13 [1,3,0,0,6,8,0,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58588 : Forces 14 118 12 [1,3,0,0,6,8,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step100446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100447⟩, step100448⟩, True.intro⟩, True.intro⟩, step100449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100451 : Forces 14 118 13 [1,3,0,0,6,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step100452 : Forces 14 118 13 [1,3,12,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100453 : Forces 14 118 13 [1,3,0,12,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step141065 : Forces 14 118 14 [1,3,0,0,6,8,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141066 : Forces 14 118 14 [1,3,13,0,6,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141067 : Forces 14 118 14 [1,3,0,13,6,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141068 : Forces 14 118 14 [1,3,0,0,6,8,12,9,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100454 : Forces 14 118 13 [1,3,0,0,6,8,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step141065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141066⟩, step141067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141069 : Forces 14 118 14 [1,3,0,0,6,8,0,9,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141070 : Forces 14 118 14 [1,3,13,0,6,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141071 : Forces 14 118 14 [1,3,0,13,6,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141072 : Forces 14 118 14 [1,3,0,0,6,8,13,9,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step100455 : Forces 14 118 13 [1,3,0,0,6,8,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step141069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141070⟩, step141071⟩, True.intro⟩, True.intro⟩, step141072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58589 : Forces 14 118 12 [1,3,0,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100452⟩, step100453⟩, True.intro⟩, True.intro⟩, step100454⟩, True.intro⟩, True.intro⟩, step100455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31753 : Forces 14 118 11 [1,3,0,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58585⟩, step58586⟩, True.intro⟩, True.intro⟩, step58587⟩, True.intro⟩, True.intro⟩, step58588⟩, step58589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58590 : Forces 14 118 12 [1,3,0,0,6,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step58591 : Forces 14 118 12 [1,3,11,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step100456 : Forces 14 118 13 [1,3,0,11,6,8,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100457 : Forces 14 118 13 [1,3,12,11,6,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step141073 : Forces 14 118 14 [1,3,0,11,6,8,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141074 : Forces 14 118 14 [1,3,13,11,6,8,12,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step141075 : Forces 14 118 14 [1,3,0,11,6,8,12,9,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141076 : Forces 14 118 14 [1,3,0,11,6,8,12,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100458 : Forces 14 118 13 [1,3,0,11,6,8,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141075⟩, True.intro⟩, step141076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100459 : Forces 14 118 13 [1,3,0,11,6,8,0,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100460 : Forces 14 118 13 [1,3,0,11,6,8,0,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58592 : Forces 14 118 12 [1,3,0,11,6,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100458⟩, True.intro⟩, step100459⟩, True.intro⟩, step100460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100461 : Forces 14 118 13 [1,3,0,0,6,8,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141077 : Forces 14 118 14 [1,3,12,0,6,8,11,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141078 : Forces 14 118 14 [1,3,12,13,6,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185431 : Forces 14 118 18 [1,3,12,0,6,8,11,9,13,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185432 : Forces 14 118 18 [1,3,12,17,6,8,11,9,13,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step185433 : Forces 14 118 18 [1,3,12,0,6,8,11,9,13,10,17,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step182101 : Forces 14 118 17 [1,3,12,0,6,8,11,9,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step185431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175925 : Forces 14 118 16 [1,3,12,0,6,8,11,9,13,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182101
  decide +kernel

theorem step165520 : Forces 14 118 15 [1,3,12,0,6,8,11,9,13,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175925
  decide +kernel

theorem step141079 : Forces 14 118 14 [1,3,12,0,6,8,11,9,13,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165520
  decide +kernel

theorem step141080 : Forces 14 118 14 [1,3,12,0,6,8,11,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100462 : Forces 14 118 13 [1,3,12,0,6,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141079⟩, True.intro⟩, step141080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141081 : Forces 14 118 14 [1,3,0,12,6,8,11,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141082 : Forces 14 118 14 [1,3,13,12,6,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step141083 : Forces 14 118 14 [1,3,0,12,6,8,11,9,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141084 : Forces 14 118 14 [1,3,0,12,6,8,11,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100463 : Forces 14 118 13 [1,3,0,12,6,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141083⟩, True.intro⟩, step141084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141085 : Forces 14 118 14 [1,3,0,0,6,8,11,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175926 : Forces 14 118 16 [1,3,13,0,6,8,11,9,12,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175927 : Forces 14 118 16 [1,3,13,15,6,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step175928 : Forces 14 118 16 [1,3,13,0,6,8,11,9,12,10,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step165521 : Forces 14 118 15 [1,3,13,0,6,8,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step175926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141086 : Forces 14 118 14 [1,3,13,0,6,8,11,9,12,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165521
  decide +kernel

theorem step141087 : Forces 14 118 14 [1,3,0,13,6,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141088 : Forces 14 118 14 [1,3,0,0,6,8,11,9,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100464 : Forces 14 118 13 [1,3,0,0,6,8,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step141085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141086⟩, step141087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100465 : Forces 14 118 13 [1,3,0,0,6,8,11,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58593 : Forces 14 118 12 [1,3,0,0,6,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100462⟩, step100463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100464⟩, True.intro⟩, step100465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100466 : Forces 14 118 13 [1,3,0,0,6,8,0,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141089 : Forces 14 118 14 [1,3,12,0,6,8,0,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141090 : Forces 14 118 14 [1,3,12,13,6,8,0,9,11,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step141091 : Forces 14 118 14 [1,3,12,0,6,8,13,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141092 : Forces 14 118 14 [1,3,12,0,6,8,0,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100467 : Forces 14 118 13 [1,3,12,0,6,8,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141090⟩, True.intro⟩, True.intro⟩, step141091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100468 : Forces 14 118 13 [1,3,0,12,6,8,0,9,11,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100469 : Forces 14 118 13 [1,3,0,0,6,8,12,9,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141093 : Forces 14 118 14 [1,3,0,0,6,8,0,9,11,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141094 : Forces 14 118 14 [1,3,13,0,6,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141095 : Forces 14 118 14 [1,3,0,13,6,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141096 : Forces 14 118 14 [1,3,0,0,6,8,13,9,11,10,12,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step100470 : Forces 14 118 13 [1,3,0,0,6,8,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step141093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141094⟩, step141095⟩, True.intro⟩, True.intro⟩, step141096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58594 : Forces 14 118 12 [1,3,0,0,6,8,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step100466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100467⟩, step100468⟩, True.intro⟩, True.intro⟩, step100469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100471 : Forces 14 118 13 [1,3,0,0,6,8,0,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step100472 : Forces 14 118 13 [1,3,12,0,6,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100473 : Forces 14 118 13 [1,3,0,12,6,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100474 : Forces 14 118 13 [1,3,0,0,6,8,12,9,0,10,11,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step100475 : Forces 14 118 13 [1,3,0,0,6,8,0,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58595 : Forces 14 118 12 [1,3,0,0,6,8,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step100471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100472⟩, step100473⟩, True.intro⟩, True.intro⟩, step100474⟩, True.intro⟩, step100475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31754 : Forces 14 118 11 [1,3,0,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58591⟩, step58592⟩, True.intro⟩, True.intro⟩, step58593⟩, True.intro⟩, step58594⟩, True.intro⟩, step58595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58596 : Forces 14 118 12 [1,3,0,0,6,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step58597 : Forces 14 118 12 [1,3,11,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58598 : Forces 14 118 12 [1,3,0,11,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step100476 : Forces 14 118 13 [1,3,0,0,6,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step100477 : Forces 14 118 13 [1,3,12,0,6,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141097 : Forces 14 118 14 [1,3,0,12,6,8,11,9,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step141098 : Forces 14 118 14 [1,3,13,12,6,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182102 : Forces 14 118 17 [1,3,0,12,6,8,11,9,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182103 : Forces 14 118 17 [1,3,16,12,6,8,11,9,13,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182104 : Forces 14 118 17 [1,3,0,12,6,8,11,9,13,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175929 : Forces 14 118 16 [1,3,0,12,6,8,11,9,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step182102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165522 : Forces 14 118 15 [1,3,0,12,6,8,11,9,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175929
  decide +kernel

theorem step141099 : Forces 14 118 14 [1,3,0,12,6,8,11,9,13,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165522
  decide +kernel

theorem step141100 : Forces 14 118 14 [1,3,0,12,6,8,11,9,0,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step100478 : Forces 14 118 13 [1,3,0,12,6,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step141097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141099⟩, step141100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141101 : Forces 14 118 14 [1,3,0,0,6,8,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141102 : Forces 14 118 14 [1,3,13,0,6,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141103 : Forces 14 118 14 [1,3,0,13,6,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141104 : Forces 14 118 14 [1,3,0,0,6,8,11,9,12,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step100479 : Forces 14 118 13 [1,3,0,0,6,8,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step141101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141102⟩, step141103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100480 : Forces 14 118 13 [1,3,0,0,6,8,11,9,0,12,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step58599 : Forces 14 118 12 [1,3,0,0,6,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step100476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100477⟩, step100478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100479⟩, step100480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100481 : Forces 14 118 13 [1,3,0,0,6,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step100482 : Forces 14 118 13 [1,3,12,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141105 : Forces 14 118 14 [1,3,0,12,6,8,0,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step141106 : Forces 14 118 14 [1,3,13,12,6,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182105 : Forces 14 118 17 [1,3,0,12,6,8,13,9,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182106 : Forces 14 118 17 [1,3,16,12,6,8,13,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182107 : Forces 14 118 17 [1,3,0,12,6,8,13,9,11,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175930 : Forces 14 118 16 [1,3,0,12,6,8,13,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165523 : Forces 14 118 15 [1,3,0,12,6,8,13,9,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175930
  decide +kernel

theorem step141107 : Forces 14 118 14 [1,3,0,12,6,8,13,9,11,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165523
  decide +kernel

theorem step141108 : Forces 14 118 14 [1,3,0,12,6,8,0,9,11,13,10,5,2] [] Required := by
  refine priced 9997 [(417,p 0xa94730939441c834618830c2),(416,p 0x992730939441c834618830c2)] ?_
  decide +kernel

theorem step100483 : Forces 14 118 13 [1,3,0,12,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step141105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141107⟩, True.intro⟩, True.intro⟩, step141108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100484 : Forces 14 118 13 [1,3,0,0,6,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step141109 : Forces 14 118 14 [1,3,0,0,6,8,0,9,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141110 : Forces 14 118 14 [1,3,13,0,6,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141111 : Forces 14 118 14 [1,3,0,13,6,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step141112 : Forces 14 118 14 [1,3,0,0,6,8,13,9,11,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step100485 : Forces 14 118 13 [1,3,0,0,6,8,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step141109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141110⟩, step141111⟩, True.intro⟩, True.intro⟩, step141112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58600 : Forces 14 118 12 [1,3,0,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step100481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100482⟩, step100483⟩, True.intro⟩, True.intro⟩, step100484⟩, True.intro⟩, True.intro⟩, step100485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100486 : Forces 14 118 13 [1,3,0,0,6,8,0,9,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step100487 : Forces 14 118 13 [1,3,12,0,6,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100488 : Forces 14 118 13 [1,3,0,12,6,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step100489 : Forces 14 118 13 [1,3,0,0,6,8,12,9,0,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step100490 : Forces 14 118 13 [1,3,0,0,6,8,0,9,12,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58601 : Forces 14 118 12 [1,3,0,0,6,8,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step100486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100487⟩, step100488⟩, True.intro⟩, True.intro⟩, step100489⟩, True.intro⟩, step100490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31755 : Forces 14 118 11 [1,3,0,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step58596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58597⟩, step58598⟩, True.intro⟩, True.intro⟩, step58599⟩, True.intro⟩, step58600⟩, step58601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17324 : Forces 14 118 10 [1,3,0,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31750⟩, step31751⟩, True.intro⟩, True.intro⟩, step31752⟩, True.intro⟩, step31753⟩, step31754⟩, step31755⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
