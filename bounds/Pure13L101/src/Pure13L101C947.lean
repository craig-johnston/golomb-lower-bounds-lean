import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33244 : Forces 13 101 9 [1,3,0,0,0,7,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71418 : Forces 13 101 10 [1,3,8,0,0,7,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step71419 : Forces 13 101 10 [1,3,8,9,0,7,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step71420 : Forces 13 101 10 [1,3,8,0,9,7,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step71421 : Forces 13 101 10 [1,3,8,0,0,7,6,9,5,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step129560 : Forces 13 101 11 [1,3,8,0,0,7,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step129561 : Forces 13 101 11 [1,3,8,10,0,7,6,0,5,9,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step129562 : Forces 13 101 11 [1,3,8,0,10,7,6,0,5,9,0,2] [] Required := by
  refine priced 10007 [(455,p 0x19316a18b499310714830a41478e41872083902),(2727,p 0x18b5884202108)] ?_
  decide +kernel

theorem step129563 : Forces 13 101 11 [1,3,8,0,0,7,6,10,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step129564 : Forces 13 101 11 [1,3,8,0,0,7,6,0,5,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71422 : Forces 13 101 10 [1,3,8,0,0,7,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129561⟩, step129562⟩, True.intro⟩, True.intro⟩, step129563⟩, True.intro⟩, True.intro⟩, step129564⟩, True.intro⟩
  decide +kernel

theorem step71423 : Forces 13 101 10 [1,3,8,0,0,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33245 : Forces 13 101 9 [1,3,8,0,0,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71419⟩, step71420⟩, True.intro⟩, True.intro⟩, step71421⟩, True.intro⟩, step71422⟩, step71423⟩, True.intro⟩
  decide +kernel

theorem step71424 : Forces 13 101 10 [1,3,0,8,0,7,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71425 : Forces 13 101 10 [1,3,9,8,0,7,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step129565 : Forces 13 101 11 [1,3,0,8,9,7,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129566 : Forces 13 101 11 [1,3,10,8,9,7,6,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step129567 : Forces 13 101 11 [1,3,0,8,9,7,6,10,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step204418 : Forces 13 101 12 [1,3,0,8,9,7,6,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204419 : Forces 13 101 12 [1,3,11,8,9,7,6,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204420 : Forces 13 101 12 [1,3,0,8,9,7,6,11,5,10,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204421 : Forces 13 101 12 [1,3,0,8,9,7,6,0,5,10,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step129568 : Forces 13 101 11 [1,3,0,8,9,7,6,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step204418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204420⟩, True.intro⟩, True.intro⟩, step204421⟩, True.intro⟩
  decide +kernel

theorem step204422 : Forces 13 101 12 [1,3,0,8,9,7,6,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204423 : Forces 13 101 12 [1,3,11,8,9,7,6,0,5,0,10,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step204424 : Forces 13 101 12 [1,3,0,8,9,7,6,11,5,0,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204425 : Forces 13 101 12 [1,3,0,8,9,7,6,0,5,11,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129569 : Forces 13 101 11 [1,3,0,8,9,7,6,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204424⟩, True.intro⟩, step204425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71426 : Forces 13 101 10 [1,3,0,8,9,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129567⟩, True.intro⟩, step129568⟩, step129569⟩, True.intro⟩
  decide +kernel

theorem step71427 : Forces 13 101 10 [1,3,0,8,0,7,6,9,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71428 : Forces 13 101 10 [1,3,0,8,0,7,6,0,5,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129570 : Forces 13 101 11 [1,3,0,8,0,7,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step129571 : Forces 13 101 11 [1,3,10,8,0,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step295281 : Forces 13 101 13 [1,3,0,8,10,7,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295282 : Forces 13 101 13 [1,3,12,8,10,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step295283 : Forces 13 101 13 [1,3,0,8,10,7,6,12,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295284 : Forces 13 101 13 [1,3,0,8,10,7,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step204426 : Forces 13 101 12 [1,3,0,8,10,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295283⟩, True.intro⟩, step295284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129572 : Forces 13 101 11 [1,3,0,8,10,7,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204426
  decide +kernel

theorem step295285 : Forces 13 101 13 [1,3,0,8,0,7,6,10,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295286 : Forces 13 101 13 [1,3,12,8,0,7,6,10,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295287 : Forces 13 101 13 [1,3,0,8,12,7,6,10,5,0,9,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295288 : Forces 13 101 13 [1,3,0,8,0,7,6,10,5,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step204427 : Forces 13 101 12 [1,3,0,8,0,7,6,10,5,0,9,2] [] Required := by
  refine splitGap ?_ step295285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295286⟩, True.intro⟩, step295287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129573 : Forces 13 101 11 [1,3,0,8,0,7,6,10,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204427
  decide +kernel

theorem step295289 : Forces 13 101 13 [1,3,0,8,0,7,6,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295290 : Forces 13 101 13 [1,3,12,8,0,7,6,0,5,10,9,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step295291 : Forces 13 101 13 [1,3,0,8,12,7,6,0,5,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step295292 : Forces 13 101 13 [1,3,0,8,0,7,6,12,5,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step204428 : Forces 13 101 12 [1,3,0,8,0,7,6,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step295289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295290⟩, True.intro⟩, step295291⟩, True.intro⟩, True.intro⟩, step295292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129574 : Forces 13 101 11 [1,3,0,8,0,7,6,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step204428
  decide +kernel

theorem step71429 : Forces 13 101 10 [1,3,0,8,0,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129571⟩, True.intro⟩, step129572⟩, True.intro⟩, True.intro⟩, step129573⟩, True.intro⟩, step129574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33246 : Forces 13 101 9 [1,3,0,8,0,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71425⟩, True.intro⟩, step71426⟩, True.intro⟩, True.intro⟩, step71427⟩, True.intro⟩, step71428⟩, step71429⟩, True.intro⟩
  decide +kernel

theorem step71430 : Forces 13 101 10 [1,3,0,0,8,7,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step71431 : Forces 13 101 10 [1,3,9,0,8,7,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step129575 : Forces 13 101 11 [1,3,0,9,8,7,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129576 : Forces 13 101 11 [1,3,10,9,8,7,6,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step129577 : Forces 13 101 11 [1,3,0,9,8,7,6,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129578 : Forces 13 101 11 [1,3,0,9,8,7,6,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step204429 : Forces 13 101 12 [1,3,0,9,8,7,6,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204430 : Forces 13 101 12 [1,3,11,9,8,7,6,0,5,0,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step204431 : Forces 13 101 12 [1,3,0,9,8,7,6,11,5,0,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step204432 : Forces 13 101 12 [1,3,0,9,8,7,6,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step129579 : Forces 13 101 11 [1,3,0,9,8,7,6,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204431⟩, True.intro⟩, step204432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71432 : Forces 13 101 10 [1,3,0,9,8,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129577⟩, True.intro⟩, step129578⟩, step129579⟩, True.intro⟩
  decide +kernel

theorem step71433 : Forces 13 101 10 [1,3,0,0,8,7,6,9,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step129580 : Forces 13 101 11 [1,3,0,0,8,7,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129581 : Forces 13 101 11 [1,3,10,0,8,7,6,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step204433 : Forces 13 101 12 [1,3,0,10,8,7,6,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204434 : Forces 13 101 12 [1,3,11,10,8,7,6,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step204435 : Forces 13 101 12 [1,3,0,10,8,7,6,11,5,9,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step204436 : Forces 13 101 12 [1,3,0,10,8,7,6,0,5,9,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step129582 : Forces 13 101 11 [1,3,0,10,8,7,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step204433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204435⟩, True.intro⟩, True.intro⟩, step204436⟩, True.intro⟩
  decide +kernel

theorem step129583 : Forces 13 101 11 [1,3,0,0,8,7,6,10,5,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129584 : Forces 13 101 11 [1,3,0,0,8,7,6,0,5,9,10,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71434 : Forces 13 101 10 [1,3,0,0,8,7,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129581⟩, step129582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129583⟩, True.intro⟩, True.intro⟩, step129584⟩, True.intro⟩
  decide +kernel

theorem step129585 : Forces 13 101 11 [1,3,0,0,8,7,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129586 : Forces 13 101 11 [1,3,10,0,8,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step295293 : Forces 13 101 13 [1,3,0,10,8,7,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295294 : Forces 13 101 13 [1,3,12,10,8,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step295295 : Forces 13 101 13 [1,3,0,10,8,7,6,12,5,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295296 : Forces 13 101 13 [1,3,0,10,8,7,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step204437 : Forces 13 101 12 [1,3,0,10,8,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295295⟩, True.intro⟩, step295296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129587 : Forces 13 101 11 [1,3,0,10,8,7,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204437
  decide +kernel

theorem step129588 : Forces 13 101 11 [1,3,0,0,8,7,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129589 : Forces 13 101 11 [1,3,0,0,8,7,6,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71435 : Forces 13 101 10 [1,3,0,0,8,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129586⟩, step129587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129588⟩, True.intro⟩, step129589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33247 : Forces 13 101 9 [1,3,0,0,8,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71431⟩, step71432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71433⟩, True.intro⟩, step71434⟩, step71435⟩, True.intro⟩
  decide +kernel

theorem step33248 : Forces 13 101 9 [1,3,0,0,0,7,6,8,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step33249 : Forces 13 101 9 [1,3,0,0,0,7,6,0,5,8,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step71436 : Forces 13 101 10 [1,3,0,0,0,7,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71437 : Forces 13 101 10 [1,3,9,0,0,7,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step204438 : Forces 13 101 12 [1,3,0,9,0,7,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295297 : Forces 13 101 13 [1,3,11,9,0,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295298 : Forces 13 101 13 [1,3,11,9,12,7,6,0,5,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step295299 : Forces 13 101 13 [1,3,11,9,0,7,6,12,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step295300 : Forces 13 101 13 [1,3,11,9,0,7,6,0,5,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step204439 : Forces 13 101 12 [1,3,11,9,0,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295298⟩, True.intro⟩, True.intro⟩, step295299⟩, True.intro⟩, step295300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295301 : Forces 13 101 13 [1,3,0,9,11,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295302 : Forces 13 101 13 [1,3,12,9,11,7,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step295303 : Forces 13 101 13 [1,3,0,9,11,7,6,12,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295304 : Forces 13 101 13 [1,3,0,9,11,7,6,0,5,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step204440 : Forces 13 101 12 [1,3,0,9,11,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295303⟩, True.intro⟩, step295304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295305 : Forces 13 101 13 [1,3,0,9,0,7,6,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295306 : Forces 13 101 13 [1,3,12,9,0,7,6,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step416008 : Forces 13 101 15 [1,3,0,9,12,7,6,11,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416009 : Forces 13 101 15 [1,3,14,9,12,7,6,11,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416010 : Forces 13 101 15 [1,3,0,9,12,7,6,11,5,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step372896 : Forces 13 101 14 [1,3,0,9,12,7,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step416008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295307 : Forces 13 101 13 [1,3,0,9,12,7,6,11,5,0,8,2] [] Required := by
  refine advance 5 7 ?_ step372896
  decide +kernel

theorem step295308 : Forces 13 101 13 [1,3,0,9,0,7,6,11,5,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step204441 : Forces 13 101 12 [1,3,0,9,0,7,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step295305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295306⟩, True.intro⟩, step295307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295309 : Forces 13 101 13 [1,3,0,9,0,7,6,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295310 : Forces 13 101 13 [1,3,12,9,0,7,6,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step295311 : Forces 13 101 13 [1,3,0,9,12,7,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295312 : Forces 13 101 13 [1,3,0,9,0,7,6,12,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step204442 : Forces 13 101 12 [1,3,0,9,0,7,6,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step295309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295310⟩, True.intro⟩, step295311⟩, True.intro⟩, True.intro⟩, step295312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129590 : Forces 13 101 11 [1,3,0,9,0,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204439⟩, True.intro⟩, step204440⟩, True.intro⟩, True.intro⟩, step204441⟩, True.intro⟩, step204442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71438 : Forces 13 101 10 [1,3,0,9,0,7,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129590
  decide +kernel

theorem step204443 : Forces 13 101 12 [1,3,0,0,9,7,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295313 : Forces 13 101 13 [1,3,11,0,9,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295314 : Forces 13 101 13 [1,3,11,12,9,7,6,0,5,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step295315 : Forces 13 101 13 [1,3,11,0,9,7,6,12,5,0,8,2] [] Required := by
  refine priced 10000 [(2222,p 0x64a5242908),(1111,p 0xa5282108),(4445,p 0x2108)] ?_
  decide +kernel

theorem step295316 : Forces 13 101 13 [1,3,11,0,9,7,6,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204444 : Forces 13 101 12 [1,3,11,0,9,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295315⟩, True.intro⟩, step295316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295317 : Forces 13 101 13 [1,3,0,11,9,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295318 : Forces 13 101 13 [1,3,12,11,9,7,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step295319 : Forces 13 101 13 [1,3,0,11,9,7,6,12,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step295320 : Forces 13 101 13 [1,3,0,11,9,7,6,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204445 : Forces 13 101 12 [1,3,0,11,9,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295319⟩, True.intro⟩, step295320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204446 : Forces 13 101 12 [1,3,0,0,9,7,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204447 : Forces 13 101 12 [1,3,0,0,9,7,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129591 : Forces 13 101 11 [1,3,0,0,9,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204444⟩, step204445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204446⟩, True.intro⟩, step204447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71439 : Forces 13 101 10 [1,3,0,0,9,7,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129591
  decide +kernel

theorem step204448 : Forces 13 101 12 [1,3,0,0,0,7,6,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204449 : Forces 13 101 12 [1,3,11,0,0,7,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295321 : Forces 13 101 13 [1,3,0,11,0,7,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295322 : Forces 13 101 13 [1,3,12,11,0,7,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step295323 : Forces 13 101 13 [1,3,0,11,12,7,6,9,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step295324 : Forces 13 101 13 [1,3,0,11,0,7,6,9,5,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step204450 : Forces 13 101 12 [1,3,0,11,0,7,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295322⟩, True.intro⟩, step295323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295325 : Forces 13 101 13 [1,3,0,0,11,7,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295326 : Forces 13 101 13 [1,3,12,0,11,7,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step295327 : Forces 13 101 13 [1,3,0,12,11,7,6,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295328 : Forces 13 101 13 [1,3,0,0,11,7,6,9,5,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step204451 : Forces 13 101 12 [1,3,0,0,11,7,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295326⟩, step295327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204452 : Forces 13 101 12 [1,3,0,0,0,7,6,9,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step129592 : Forces 13 101 11 [1,3,0,0,0,7,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204449⟩, step204450⟩, step204451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71440 : Forces 13 101 10 [1,3,0,0,0,7,6,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129592
  decide +kernel

theorem step204453 : Forces 13 101 12 [1,3,0,0,0,7,6,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204454 : Forces 13 101 12 [1,3,11,0,0,7,6,0,5,9,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step295329 : Forces 13 101 13 [1,3,0,11,0,7,6,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295330 : Forces 13 101 13 [1,3,12,11,0,7,6,0,5,9,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e2948),(1666,p 0x8420314a)] ?_
  decide +kernel

theorem step295331 : Forces 13 101 13 [1,3,0,11,12,7,6,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step295332 : Forces 13 101 13 [1,3,0,11,0,7,6,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204455 : Forces 13 101 12 [1,3,0,11,0,7,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step295329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295330⟩, True.intro⟩, step295331⟩, True.intro⟩, True.intro⟩, step295332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204456 : Forces 13 101 12 [1,3,0,0,11,7,6,0,5,9,8,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step204457 : Forces 13 101 12 [1,3,0,0,0,7,6,11,5,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129593 : Forces 13 101 11 [1,3,0,0,0,7,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step204453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204454⟩, step204455⟩, step204456⟩, True.intro⟩, True.intro⟩, step204457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71441 : Forces 13 101 10 [1,3,0,0,0,7,6,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129593
  decide +kernel

theorem step33250 : Forces 13 101 9 [1,3,0,0,0,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71437⟩, step71438⟩, step71439⟩, True.intro⟩, True.intro⟩, step71440⟩, True.intro⟩, step71441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14671 : Forces 13 101 8 [1,3,0,0,0,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33245⟩, step33246⟩, step33247⟩, True.intro⟩, True.intro⟩, step33248⟩, True.intro⟩, step33249⟩, step33250⟩, True.intro⟩
  decide +kernel

theorem step33251 : Forces 13 101 9 [1,3,0,0,0,0,6,7,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step33252 : Forces 13 101 9 [1,3,8,0,0,0,6,7,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step71442 : Forces 13 101 10 [1,3,0,8,0,0,6,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71443 : Forces 13 101 10 [1,3,9,8,0,0,6,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71444 : Forces 13 101 10 [1,3,0,8,9,0,6,7,5,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step71445 : Forces 13 101 10 [1,3,0,8,0,9,6,7,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71446 : Forces 13 101 10 [1,3,0,8,0,0,6,7,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129594 : Forces 13 101 11 [1,3,0,8,0,0,6,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step129595 : Forces 13 101 11 [1,3,10,8,0,0,6,7,5,0,9,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step129596 : Forces 13 101 11 [1,3,0,8,10,0,6,7,5,0,9,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step416011 : Forces 13 101 15 [1,3,0,8,0,10,6,7,5,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step416012 : Forces 13 101 15 [1,3,14,8,0,10,6,7,5,0,9,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step416013 : Forces 13 101 15 [1,3,0,8,14,10,6,7,5,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step416014 : Forces 13 101 15 [1,3,0,8,0,10,6,7,5,14,9,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step372897 : Forces 13 101 14 [1,3,0,8,0,10,6,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step416011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416012⟩, True.intro⟩, step416013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295333 : Forces 13 101 13 [1,3,0,8,0,10,6,7,5,0,9,2] [] Required := by
  refine advance 6 8 ?_ step372897
  decide +kernel

theorem step204458 : Forces 13 101 12 [1,3,0,8,0,10,6,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step295333
  decide +kernel

theorem step129597 : Forces 13 101 11 [1,3,0,8,0,10,6,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204458
  decide +kernel

theorem step129598 : Forces 13 101 11 [1,3,0,8,0,0,6,7,5,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step71447 : Forces 13 101 10 [1,3,0,8,0,0,6,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129595⟩, True.intro⟩, step129596⟩, step129597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33253 : Forces 13 101 9 [1,3,0,8,0,0,6,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71443⟩, True.intro⟩, step71444⟩, step71445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71446⟩, step71447⟩, True.intro⟩
  decide +kernel

theorem step33254 : Forces 13 101 9 [1,3,0,0,8,0,6,7,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step33255 : Forces 13 101 9 [1,3,0,0,0,8,6,7,5,0,0,2] [] Required := by
  refine priced 10000 [(230,p 0x659314918a40c51c528c4d334618830c2),(460,p 0x1964c524529044d24418820c2),(574,p 0x1964b52452903cd24418820c2),(345,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step33256 : Forces 13 101 9 [1,3,0,0,0,0,6,7,5,8,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step71448 : Forces 13 101 10 [1,3,0,0,0,0,6,7,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step71449 : Forces 13 101 10 [1,3,9,0,0,0,6,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step204459 : Forces 13 101 12 [1,3,0,9,0,0,6,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204460 : Forces 13 101 12 [1,3,11,9,0,0,6,7,5,0,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5247962948),(3333,p 0xa5287962948)] ?_
  decide +kernel

theorem step416015 : Forces 13 101 15 [1,3,0,9,11,0,6,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step416016 : Forces 13 101 15 [1,3,14,9,11,0,6,7,5,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step416017 : Forces 13 101 15 [1,3,0,9,11,14,6,7,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step416018 : Forces 13 101 15 [1,3,0,9,11,0,6,7,5,14,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372898 : Forces 13 101 14 [1,3,0,9,11,0,6,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step416015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416016⟩, True.intro⟩, True.intro⟩, step416017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295334 : Forces 13 101 13 [1,3,0,9,11,0,6,7,5,0,8,2] [] Required := by
  refine advance 6 8 ?_ step372898
  decide +kernel

theorem step204461 : Forces 13 101 12 [1,3,0,9,11,0,6,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295334
  decide +kernel

theorem step416019 : Forces 13 101 15 [1,3,0,9,0,11,6,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step416020 : Forces 13 101 15 [1,3,14,9,0,11,6,7,5,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step437089 : Forces 13 101 16 [1,3,0,9,14,11,6,7,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437090 : Forces 13 101 16 [1,3,15,9,14,11,6,7,5,0,8,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step437091 : Forces 13 101 16 [1,3,0,9,14,11,6,7,5,15,8,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step416021 : Forces 13 101 15 [1,3,0,9,14,11,6,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step437089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416022 : Forces 13 101 15 [1,3,0,9,0,11,6,7,5,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step372899 : Forces 13 101 14 [1,3,0,9,0,11,6,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step416019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416020⟩, True.intro⟩, step416021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295335 : Forces 13 101 13 [1,3,0,9,0,11,6,7,5,0,8,2] [] Required := by
  refine advance 6 8 ?_ step372899
  decide +kernel

theorem step204462 : Forces 13 101 12 [1,3,0,9,0,11,6,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295335
  decide +kernel

theorem step204463 : Forces 13 101 12 [1,3,0,9,0,0,6,7,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step129599 : Forces 13 101 11 [1,3,0,9,0,0,6,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step204459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204460⟩, True.intro⟩, step204461⟩, step204462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71450 : Forces 13 101 10 [1,3,0,9,0,0,6,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129599
  decide +kernel

theorem step71451 : Forces 13 101 10 [1,3,0,0,9,0,6,7,5,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step71452 : Forces 13 101 10 [1,3,0,0,0,9,6,7,5,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step71453 : Forces 13 101 10 [1,3,0,0,0,0,6,7,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step33257 : Forces 13 101 9 [1,3,0,0,0,0,6,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step71448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71449⟩, step71450⟩, step71451⟩, step71452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14672 : Forces 13 101 8 [1,3,0,0,0,0,6,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step33251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33252⟩, step33253⟩, step33254⟩, step33255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33256⟩, step33257⟩, True.intro⟩
  decide +kernel

end Pure13L101
