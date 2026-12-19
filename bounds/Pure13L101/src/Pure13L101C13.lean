import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21857 : Forces 13 101 9 [1,2,0,0,0,4,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21858 : Forces 13 101 9 [1,2,8,0,0,4,0,7,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49469 : Forces 13 101 10 [1,2,0,8,0,4,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49470 : Forces 13 101 10 [1,2,9,8,0,4,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49471 : Forces 13 101 10 [1,2,0,8,9,4,0,7,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step100119 : Forces 13 101 11 [1,2,0,8,0,4,9,7,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100120 : Forces 13 101 11 [1,2,10,8,0,4,9,7,0,0,6,5] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step100121 : Forces 13 101 11 [1,2,0,8,10,4,9,7,0,0,6,5] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c24418820c2),(313,p 0x32a92940949c4a4c24418820c2),(156,p 0xca64a5024318818c2),(938,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step100122 : Forces 13 101 11 [1,2,0,8,0,4,9,7,10,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100123 : Forces 13 101 11 [1,2,0,8,0,4,9,7,0,10,6,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step49472 : Forces 13 101 10 [1,2,0,8,0,4,9,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step100119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100120⟩, True.intro⟩, step100121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100122⟩, step100123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100124 : Forces 13 101 11 [1,2,0,8,0,4,0,7,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100125 : Forces 13 101 11 [1,2,10,8,0,4,0,7,9,0,6,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step100126 : Forces 13 101 11 [1,2,0,8,10,4,0,7,9,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100127 : Forces 13 101 11 [1,2,0,8,0,4,10,7,9,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100128 : Forces 13 101 11 [1,2,0,8,0,4,0,7,9,10,6,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49473 : Forces 13 101 10 [1,2,0,8,0,4,0,7,9,0,6,5] [] Required := by
  refine splitGap ?_ step100124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100125⟩, True.intro⟩, step100126⟩, True.intro⟩, step100127⟩, True.intro⟩, True.intro⟩, step100128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100129 : Forces 13 101 11 [1,2,0,8,0,4,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100130 : Forces 13 101 11 [1,2,10,8,0,4,0,7,0,9,6,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step100131 : Forces 13 101 11 [1,2,0,8,10,4,0,7,0,9,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step253125 : Forces 13 101 13 [1,2,0,8,0,4,10,7,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253126 : Forces 13 101 13 [1,2,12,8,0,4,10,7,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step253127 : Forces 13 101 13 [1,2,0,8,12,4,10,7,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step253128 : Forces 13 101 13 [1,2,0,8,0,4,10,7,12,9,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step165746 : Forces 13 101 12 [1,2,0,8,0,4,10,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step253125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253126⟩, True.intro⟩, step253127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100132 : Forces 13 101 11 [1,2,0,8,0,4,10,7,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165746
  decide +kernel

theorem step100133 : Forces 13 101 11 [1,2,0,8,0,4,0,7,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49474 : Forces 13 101 10 [1,2,0,8,0,4,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step100129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100130⟩, True.intro⟩, step100131⟩, True.intro⟩, step100132⟩, True.intro⟩, step100133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21859 : Forces 13 101 9 [1,2,0,8,0,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49470⟩, True.intro⟩, step49471⟩, True.intro⟩, step49472⟩, True.intro⟩, step49473⟩, step49474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49475 : Forces 13 101 10 [1,2,0,0,8,4,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49476 : Forces 13 101 10 [1,2,9,0,8,4,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49477 : Forces 13 101 10 [1,2,0,9,8,4,0,7,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49478 : Forces 13 101 10 [1,2,0,0,8,4,9,7,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step100134 : Forces 13 101 11 [1,2,0,0,8,4,0,7,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step100135 : Forces 13 101 11 [1,2,10,0,8,4,0,7,9,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step100136 : Forces 13 101 11 [1,2,0,10,8,4,0,7,9,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100137 : Forces 13 101 11 [1,2,0,0,8,4,10,7,9,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step100138 : Forces 13 101 11 [1,2,0,0,8,4,0,7,9,10,6,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49479 : Forces 13 101 10 [1,2,0,0,8,4,0,7,9,0,6,5] [] Required := by
  refine splitGap ?_ step100134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100135⟩, step100136⟩, True.intro⟩, True.intro⟩, step100137⟩, True.intro⟩, True.intro⟩, step100138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100139 : Forces 13 101 11 [1,2,0,0,8,4,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100140 : Forces 13 101 11 [1,2,10,0,8,4,0,7,0,9,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step100141 : Forces 13 101 11 [1,2,0,10,8,4,0,7,0,9,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100142 : Forces 13 101 11 [1,2,0,0,8,4,10,7,0,9,6,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e252612929134618830c2),(555,p 0xa92940b1c318818c2),(556,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349053 : Forces 13 101 14 [1,2,0,0,8,4,0,7,10,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step349054 : Forces 13 101 14 [1,2,13,0,8,4,0,7,10,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349055 : Forces 13 101 14 [1,2,0,13,8,4,0,7,10,9,6,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step349056 : Forces 13 101 14 [1,2,0,0,8,4,13,7,10,9,6,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253129 : Forces 13 101 13 [1,2,0,0,8,4,0,7,10,9,6,5] [] Required := by
  refine splitGap ?_ step349053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349054⟩, step349055⟩, True.intro⟩, True.intro⟩, step349056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165747 : Forces 13 101 12 [1,2,0,0,8,4,0,7,10,9,6,5] [] Required := by
  refine advance 4 6 ?_ step253129
  decide +kernel

theorem step100143 : Forces 13 101 11 [1,2,0,0,8,4,0,7,10,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165747
  decide +kernel

theorem step49480 : Forces 13 101 10 [1,2,0,0,8,4,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step100139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100140⟩, step100141⟩, True.intro⟩, True.intro⟩, step100142⟩, True.intro⟩, step100143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21860 : Forces 13 101 9 [1,2,0,0,8,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49476⟩, step49477⟩, True.intro⟩, True.intro⟩, step49478⟩, True.intro⟩, step49479⟩, step49480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49481 : Forces 13 101 10 [1,2,0,0,0,4,8,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step49482 : Forces 13 101 10 [1,2,9,0,0,4,8,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100144 : Forces 13 101 11 [1,2,0,9,0,4,8,7,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100145 : Forces 13 101 11 [1,2,10,9,0,4,8,7,0,0,6,5] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step100146 : Forces 13 101 11 [1,2,0,9,10,4,8,7,0,0,6,5] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step100147 : Forces 13 101 11 [1,2,0,9,0,4,8,7,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step349057 : Forces 13 101 14 [1,2,0,9,0,4,8,7,0,10,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349058 : Forces 13 101 14 [1,2,13,9,0,4,8,7,0,10,6,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step403928 : Forces 13 101 15 [1,2,0,9,13,4,8,7,0,10,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403929 : Forces 13 101 15 [1,2,14,9,13,4,8,7,0,10,6,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step403930 : Forces 13 101 15 [1,2,0,9,13,4,8,7,14,10,6,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step349059 : Forces 13 101 14 [1,2,0,9,13,4,8,7,0,10,6,5] [] Required := by
  refine splitGap ?_ step403928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349060 : Forces 13 101 14 [1,2,0,9,0,4,8,7,13,10,6,5] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step253130 : Forces 13 101 13 [1,2,0,9,0,4,8,7,0,10,6,5] [] Required := by
  refine splitGap ?_ step349057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349058⟩, True.intro⟩, step349059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165748 : Forces 13 101 12 [1,2,0,9,0,4,8,7,0,10,6,5] [] Required := by
  refine advance 5 7 ?_ step253130
  decide +kernel

theorem step100148 : Forces 13 101 11 [1,2,0,9,0,4,8,7,0,10,6,5] [] Required := by
  refine advance 10 12 ?_ step165748
  decide +kernel

theorem step49483 : Forces 13 101 10 [1,2,0,9,0,4,8,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step100144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100145⟩, True.intro⟩, step100146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100147⟩, step100148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49484 : Forces 13 101 10 [1,2,0,0,9,4,8,7,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49485 : Forces 13 101 10 [1,2,0,0,0,4,8,7,9,0,6,5] [] Required := by
  refine priced 9999 [(245,p 0x19314918a40c51c628c5513c718838c2),(147,p 0x64c524529044d24418820c2),(784,p 0x3262923cd24418820c2),(49,p 0x2e52923c91c318818c2),(197,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step49486 : Forces 13 101 10 [1,2,0,0,0,4,8,7,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step21861 : Forces 13 101 9 [1,2,0,0,0,4,8,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49482⟩, step49483⟩, step49484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49485⟩, step49486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49487 : Forces 13 101 10 [1,2,0,0,0,4,0,7,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49488 : Forces 13 101 10 [1,2,9,0,0,4,0,7,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49489 : Forces 13 101 10 [1,2,0,9,0,4,0,7,8,0,6,5] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step100149 : Forces 13 101 11 [1,2,0,0,9,4,0,7,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step100150 : Forces 13 101 11 [1,2,10,0,9,4,0,7,8,0,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step100151 : Forces 13 101 11 [1,2,0,10,9,4,0,7,8,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100152 : Forces 13 101 11 [1,2,0,0,9,4,10,7,8,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100153 : Forces 13 101 11 [1,2,0,0,9,4,0,7,8,10,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step49490 : Forces 13 101 10 [1,2,0,0,9,4,0,7,8,0,6,5] [] Required := by
  refine splitGap ?_ step100149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100150⟩, step100151⟩, True.intro⟩, True.intro⟩, step100152⟩, True.intro⟩, True.intro⟩, step100153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49491 : Forces 13 101 10 [1,2,0,0,0,4,9,7,8,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49492 : Forces 13 101 10 [1,2,0,0,0,4,0,7,8,9,6,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21862 : Forces 13 101 9 [1,2,0,0,0,4,0,7,8,0,6,5] [] Required := by
  refine splitGap ?_ step49487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49488⟩, step49489⟩, step49490⟩, True.intro⟩, step49491⟩, True.intro⟩, True.intro⟩, step49492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49493 : Forces 13 101 10 [1,2,0,0,0,4,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49494 : Forces 13 101 10 [1,2,9,0,0,4,0,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100154 : Forces 13 101 11 [1,2,0,9,0,4,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100155 : Forces 13 101 11 [1,2,10,9,0,4,0,7,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step100156 : Forces 13 101 11 [1,2,0,9,10,4,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100157 : Forces 13 101 11 [1,2,0,9,0,4,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100158 : Forces 13 101 11 [1,2,0,9,0,4,0,7,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49495 : Forces 13 101 10 [1,2,0,9,0,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step100154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100155⟩, True.intro⟩, step100156⟩, True.intro⟩, step100157⟩, True.intro⟩, step100158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100159 : Forces 13 101 11 [1,2,0,0,9,4,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100160 : Forces 13 101 11 [1,2,10,0,9,4,0,7,0,8,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step100161 : Forces 13 101 11 [1,2,0,10,9,4,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100162 : Forces 13 101 11 [1,2,0,0,9,4,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100163 : Forces 13 101 11 [1,2,0,0,9,4,0,7,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step49496 : Forces 13 101 10 [1,2,0,0,9,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step100159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100160⟩, step100161⟩, True.intro⟩, True.intro⟩, step100162⟩, True.intro⟩, step100163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100164 : Forces 13 101 11 [1,2,0,0,0,4,9,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100165 : Forces 13 101 11 [1,2,10,0,0,4,9,7,0,8,6,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step253131 : Forces 13 101 13 [1,2,0,10,0,4,9,7,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253132 : Forces 13 101 13 [1,2,12,10,0,4,9,7,0,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253133 : Forces 13 101 13 [1,2,0,10,12,4,9,7,0,8,6,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step253134 : Forces 13 101 13 [1,2,0,10,0,4,9,7,12,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165749 : Forces 13 101 12 [1,2,0,10,0,4,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step253131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253132⟩, True.intro⟩, step253133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100166 : Forces 13 101 11 [1,2,0,10,0,4,9,7,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165749
  decide +kernel

theorem step100167 : Forces 13 101 11 [1,2,0,0,10,4,9,7,0,8,6,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step100168 : Forces 13 101 11 [1,2,0,0,0,4,9,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step49497 : Forces 13 101 10 [1,2,0,0,0,4,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step100164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100165⟩, step100166⟩, step100167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49498 : Forces 13 101 10 [1,2,0,0,0,4,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21863 : Forces 13 101 9 [1,2,0,0,0,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step49493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49494⟩, step49495⟩, step49496⟩, True.intro⟩, step49497⟩, True.intro⟩, step49498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10274 : Forces 13 101 8 [1,2,0,0,0,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step21857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21858⟩, step21859⟩, step21860⟩, True.intro⟩, step21861⟩, True.intro⟩, step21862⟩, step21863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21864 : Forces 13 101 9 [1,2,0,0,0,4,0,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21865 : Forces 13 101 9 [1,2,8,0,0,4,0,0,7,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49499 : Forces 13 101 10 [1,2,0,8,0,4,0,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49500 : Forces 13 101 10 [1,2,9,8,0,4,0,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49501 : Forces 13 101 10 [1,2,0,8,9,4,0,0,7,0,6,5] [] Required := by
  refine priced 10002 [(185,p 0x19314932a94730939441c834618830c2),(371,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step49502 : Forces 13 101 10 [1,2,0,8,0,4,9,0,7,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49503 : Forces 13 101 10 [1,2,0,8,0,4,0,9,7,0,6,5] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step49504 : Forces 13 101 10 [1,2,0,8,0,4,0,0,7,9,6,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step21866 : Forces 13 101 9 [1,2,0,8,0,4,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49500⟩, True.intro⟩, step49501⟩, True.intro⟩, step49502⟩, step49503⟩, True.intro⟩, step49504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49505 : Forces 13 101 10 [1,2,0,0,8,4,0,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step49506 : Forces 13 101 10 [1,2,9,0,8,4,0,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49507 : Forces 13 101 10 [1,2,0,9,8,4,0,0,7,0,6,5] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step100169 : Forces 13 101 11 [1,2,0,0,8,4,9,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100170 : Forces 13 101 11 [1,2,10,0,8,4,9,0,7,0,6,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step100171 : Forces 13 101 11 [1,2,0,10,8,4,9,0,7,0,6,5] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100172 : Forces 13 101 11 [1,2,0,0,8,4,9,10,7,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100173 : Forces 13 101 11 [1,2,0,0,8,4,9,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49508 : Forces 13 101 10 [1,2,0,0,8,4,9,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step100169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100170⟩, step100171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100172⟩, True.intro⟩, step100173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100174 : Forces 13 101 11 [1,2,0,0,8,4,0,9,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step100175 : Forces 13 101 11 [1,2,10,0,8,4,0,9,7,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step100176 : Forces 13 101 11 [1,2,0,10,8,4,0,9,7,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100177 : Forces 13 101 11 [1,2,0,0,8,4,10,9,7,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100178 : Forces 13 101 11 [1,2,0,0,8,4,0,9,7,10,6,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49509 : Forces 13 101 10 [1,2,0,0,8,4,0,9,7,0,6,5] [] Required := by
  refine splitGap ?_ step100174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100175⟩, step100176⟩, True.intro⟩, True.intro⟩, step100177⟩, True.intro⟩, True.intro⟩, step100178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49510 : Forces 13 101 10 [1,2,0,0,8,4,0,0,7,9,6,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21867 : Forces 13 101 9 [1,2,0,0,8,4,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49506⟩, step49507⟩, True.intro⟩, True.intro⟩, step49508⟩, step49509⟩, True.intro⟩, step49510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49511 : Forces 13 101 10 [1,2,0,0,0,4,8,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49512 : Forces 13 101 10 [1,2,9,0,0,4,8,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49513 : Forces 13 101 10 [1,2,0,9,0,4,8,0,7,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100179 : Forces 13 101 11 [1,2,0,0,9,4,8,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100180 : Forces 13 101 11 [1,2,10,0,9,4,8,0,7,0,6,5] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step100181 : Forces 13 101 11 [1,2,0,10,9,4,8,0,7,0,6,5] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100182 : Forces 13 101 11 [1,2,0,0,9,4,8,10,7,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100183 : Forces 13 101 11 [1,2,0,0,9,4,8,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49514 : Forces 13 101 10 [1,2,0,0,9,4,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step100179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100180⟩, step100181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100182⟩, True.intro⟩, step100183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49515 : Forces 13 101 10 [1,2,0,0,0,4,8,9,7,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49516 : Forces 13 101 10 [1,2,0,0,0,4,8,0,7,9,6,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21868 : Forces 13 101 9 [1,2,0,0,0,4,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49512⟩, step49513⟩, step49514⟩, True.intro⟩, True.intro⟩, step49515⟩, True.intro⟩, step49516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49517 : Forces 13 101 10 [1,2,0,0,0,4,0,8,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49518 : Forces 13 101 10 [1,2,9,0,0,4,0,8,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49519 : Forces 13 101 10 [1,2,0,9,0,4,0,8,7,0,6,5] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step100184 : Forces 13 101 11 [1,2,0,0,9,4,0,8,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step100185 : Forces 13 101 11 [1,2,10,0,9,4,0,8,7,0,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step100186 : Forces 13 101 11 [1,2,0,10,9,4,0,8,7,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100187 : Forces 13 101 11 [1,2,0,0,9,4,10,8,7,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100188 : Forces 13 101 11 [1,2,0,0,9,4,0,8,7,10,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step49520 : Forces 13 101 10 [1,2,0,0,9,4,0,8,7,0,6,5] [] Required := by
  refine splitGap ?_ step100184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100185⟩, step100186⟩, True.intro⟩, True.intro⟩, step100187⟩, True.intro⟩, True.intro⟩, step100188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49521 : Forces 13 101 10 [1,2,0,0,0,4,9,8,7,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49522 : Forces 13 101 10 [1,2,0,0,0,4,0,8,7,9,6,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21869 : Forces 13 101 9 [1,2,0,0,0,4,0,8,7,0,6,5] [] Required := by
  refine splitGap ?_ step49517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49518⟩, step49519⟩, step49520⟩, True.intro⟩, step49521⟩, True.intro⟩, True.intro⟩, step49522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21870 : Forces 13 101 9 [1,2,0,0,0,4,0,0,7,8,6,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10275 : Forces 13 101 8 [1,2,0,0,0,4,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step21864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21865⟩, step21866⟩, step21867⟩, True.intro⟩, step21868⟩, step21869⟩, True.intro⟩, step21870⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
