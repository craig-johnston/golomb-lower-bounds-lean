import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28760 : Forces 14 118 11 [1,3,0,7,0,0,5,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28761 : Forces 14 118 11 [1,3,10,7,0,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd5a8baa520e4cf1ca40a51852882942),(715,p 0xd96b5154c841c7962948),(357,p 0xd96b51544841c7962948),(714,p 0x16b59544841c7962948)] ?_
  decide +kernel

theorem step28762 : Forces 14 118 11 [1,3,0,7,10,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 10002 [(429,p 0x6cd5a8daa520e4c831441882c518828c2),(500,p 0x6cd5a8daa520e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c418820c2),(72,p 0x6cd5a8aaa4a0e44831439882c418820c2),(214,p 0xb5ac4210)] ?_
  decide +kernel

theorem step53013 : Forces 14 118 12 [1,3,0,7,0,10,5,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53014 : Forces 14 118 12 [1,3,11,7,0,10,5,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53015 : Forces 14 118 12 [1,3,0,7,11,10,5,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92448 : Forces 14 118 13 [1,3,0,7,0,10,5,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92449 : Forces 14 118 13 [1,3,12,7,0,10,5,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92450 : Forces 14 118 13 [1,3,0,7,12,10,5,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step92451 : Forces 14 118 13 [1,3,0,7,0,10,5,11,12,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92452 : Forces 14 118 13 [1,3,0,7,0,10,5,11,0,9,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step53016 : Forces 14 118 12 [1,3,0,7,0,10,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92449⟩, True.intro⟩, step92450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92451⟩, True.intro⟩, step92452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92453 : Forces 14 118 13 [1,3,0,7,0,10,5,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92454 : Forces 14 118 13 [1,3,12,7,0,10,5,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92455 : Forces 14 118 13 [1,3,0,7,12,10,5,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92456 : Forces 14 118 13 [1,3,0,7,0,10,5,12,11,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92457 : Forces 14 118 13 [1,3,0,7,0,10,5,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53017 : Forces 14 118 12 [1,3,0,7,0,10,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step92453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92454⟩, True.intro⟩, step92455⟩, True.intro⟩, True.intro⟩, step92456⟩, True.intro⟩, True.intro⟩, step92457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53018 : Forces 14 118 12 [1,3,0,7,0,10,5,0,0,9,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28763 : Forces 14 118 11 [1,3,0,7,0,10,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53014⟩, True.intro⟩, step53015⟩, True.intro⟩, True.intro⟩, step53016⟩, step53017⟩, True.intro⟩, step53018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53019 : Forces 14 118 12 [1,3,0,7,0,0,5,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53020 : Forces 14 118 12 [1,3,11,7,0,0,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53021 : Forces 14 118 12 [1,3,0,7,11,0,5,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step92458 : Forces 14 118 13 [1,3,0,7,0,11,5,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92459 : Forces 14 118 13 [1,3,12,7,0,11,5,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92460 : Forces 14 118 13 [1,3,0,7,12,11,5,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step92461 : Forces 14 118 13 [1,3,0,7,0,11,5,10,12,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92462 : Forces 14 118 13 [1,3,0,7,0,11,5,10,0,9,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step53022 : Forces 14 118 12 [1,3,0,7,0,11,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92459⟩, True.intro⟩, step92460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92461⟩, True.intro⟩, step92462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53023 : Forces 14 118 12 [1,3,0,7,0,0,5,10,11,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a49a239482c518828c2),(1,p 0xd9ab50b5a499e31482c418820c2)] ?_
  decide +kernel

theorem step92463 : Forces 14 118 13 [1,3,0,7,0,0,5,10,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step92464 : Forces 14 118 13 [1,3,12,7,0,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92465 : Forces 14 118 13 [1,3,0,7,12,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92466 : Forces 14 118 13 [1,3,0,7,0,12,5,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92467 : Forces 14 118 13 [1,3,0,7,0,0,5,10,12,9,11,6,2] [] Required := by
  refine priced 33 [(1,p 0x9a241482c518828c2),(4,p 0x89e294824418820c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step53024 : Forces 14 118 12 [1,3,0,7,0,0,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step92463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92464⟩, True.intro⟩, step92465⟩, step92466⟩, True.intro⟩, True.intro⟩, step92467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28764 : Forces 14 118 11 [1,3,0,7,0,0,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53020⟩, True.intro⟩, step53021⟩, step53022⟩, True.intro⟩, True.intro⟩, step53023⟩, True.intro⟩, step53024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28765 : Forces 14 118 11 [1,3,0,7,0,0,5,0,10,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step53025 : Forces 14 118 12 [1,3,0,7,0,0,5,0,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53026 : Forces 14 118 12 [1,3,11,7,0,0,5,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step53027 : Forces 14 118 12 [1,3,0,7,11,0,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step53028 : Forces 14 118 12 [1,3,0,7,0,11,5,0,0,9,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53029 : Forces 14 118 12 [1,3,0,7,0,0,5,11,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step53030 : Forces 14 118 12 [1,3,0,7,0,0,5,0,11,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28766 : Forces 14 118 11 [1,3,0,7,0,0,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step53025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53026⟩, True.intro⟩, step53027⟩, step53028⟩, True.intro⟩, step53029⟩, step53030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15360 : Forces 14 118 10 [1,3,0,7,0,0,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28761⟩, True.intro⟩, step28762⟩, step28763⟩, True.intro⟩, step28764⟩, step28765⟩, True.intro⟩, step28766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28767 : Forces 14 118 11 [1,3,0,7,0,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28768 : Forces 14 118 11 [1,3,10,7,0,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step28769 : Forces 14 118 11 [1,3,0,7,10,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28770 : Forces 14 118 11 [1,3,0,7,0,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28771 : Forces 14 118 11 [1,3,0,7,0,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step53031 : Forces 14 118 12 [1,3,0,7,0,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53032 : Forces 14 118 12 [1,3,11,7,0,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92468 : Forces 14 118 13 [1,3,0,7,11,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92469 : Forces 14 118 13 [1,3,12,7,11,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92470 : Forces 14 118 13 [1,3,0,7,11,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92471 : Forces 14 118 13 [1,3,0,7,11,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92472 : Forces 14 118 13 [1,3,0,7,11,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step53033 : Forces 14 118 12 [1,3,0,7,11,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92469⟩, True.intro⟩, True.intro⟩, step92470⟩, True.intro⟩, step92471⟩, True.intro⟩, step92472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92473 : Forces 14 118 13 [1,3,0,7,0,11,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92474 : Forces 14 118 13 [1,3,12,7,0,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135747 : Forces 14 118 14 [1,3,0,7,12,11,5,0,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135748 : Forces 14 118 14 [1,3,13,7,12,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135749 : Forces 14 118 14 [1,3,0,7,12,11,5,13,10,0,9,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step135750 : Forces 14 118 14 [1,3,0,7,12,11,5,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step92475 : Forces 14 118 13 [1,3,0,7,12,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step135747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135749⟩, True.intro⟩, step135750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92476 : Forces 14 118 13 [1,3,0,7,0,11,5,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92477 : Forces 14 118 13 [1,3,0,7,0,11,5,0,10,12,9,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53034 : Forces 14 118 12 [1,3,0,7,0,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92474⟩, True.intro⟩, step92475⟩, True.intro⟩, True.intro⟩, step92476⟩, True.intro⟩, step92477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92478 : Forces 14 118 13 [1,3,0,7,0,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92479 : Forces 14 118 13 [1,3,12,7,0,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135751 : Forces 14 118 14 [1,3,0,7,12,0,5,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135752 : Forces 14 118 14 [1,3,13,7,12,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162325 : Forces 14 118 15 [1,3,0,7,12,13,5,11,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162326 : Forces 14 118 15 [1,3,14,7,12,13,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162327 : Forces 14 118 15 [1,3,0,7,12,13,5,11,10,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step135753 : Forces 14 118 14 [1,3,0,7,12,13,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step162325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135754 : Forces 14 118 14 [1,3,0,7,12,0,5,11,10,13,9,6,2] [] Required := by
  refine priced 9999 [(370,p 0x4c831441882c518828c2),(371,p 0x4c831439882c518828c2),(370,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step92480 : Forces 14 118 13 [1,3,0,7,12,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step135751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135752⟩, True.intro⟩, True.intro⟩, step135753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92481 : Forces 14 118 13 [1,3,0,7,0,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92482 : Forces 14 118 13 [1,3,0,7,0,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53035 : Forces 14 118 12 [1,3,0,7,0,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92479⟩, True.intro⟩, step92480⟩, step92481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53036 : Forces 14 118 12 [1,3,0,7,0,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28772 : Forces 14 118 11 [1,3,0,7,0,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step53031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53032⟩, True.intro⟩, step53033⟩, step53034⟩, True.intro⟩, step53035⟩, True.intro⟩, step53036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53037 : Forces 14 118 12 [1,3,0,7,0,0,5,0,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53038 : Forces 14 118 12 [1,3,11,7,0,0,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53039 : Forces 14 118 12 [1,3,0,7,11,0,5,0,0,10,9,6,2] [] Required := by
  refine priced 9999 [(667,p 0xdaa520e44831439882c518828c2),(666,p 0xbaa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step53040 : Forces 14 118 12 [1,3,0,7,0,11,5,0,0,10,9,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step92483 : Forces 14 118 13 [1,3,0,7,0,0,5,11,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step92484 : Forces 14 118 13 [1,3,12,7,0,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92485 : Forces 14 118 13 [1,3,0,7,12,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step92486 : Forces 14 118 13 [1,3,0,7,0,12,5,11,0,10,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92487 : Forces 14 118 13 [1,3,0,7,0,0,5,11,12,10,9,6,2] [] Required := by
  refine priced 33 [(1,p 0x9a241482c518828c2),(4,p 0x89e294824418820c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step53041 : Forces 14 118 12 [1,3,0,7,0,0,5,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step92483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92484⟩, True.intro⟩, step92485⟩, step92486⟩, True.intro⟩, True.intro⟩, step92487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53042 : Forces 14 118 12 [1,3,0,7,0,0,5,0,11,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28773 : Forces 14 118 11 [1,3,0,7,0,0,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step53037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53038⟩, True.intro⟩, step53039⟩, step53040⟩, True.intro⟩, step53041⟩, step53042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15361 : Forces 14 118 10 [1,3,0,7,0,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28768⟩, True.intro⟩, step28769⟩, step28770⟩, True.intro⟩, step28771⟩, step28772⟩, step28773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15362 : Forces 14 118 10 [1,3,0,0,7,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28774 : Forces 14 118 11 [1,3,9,0,7,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step28775 : Forces 14 118 11 [1,3,9,10,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step28776 : Forces 14 118 11 [1,3,9,0,7,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step28777 : Forces 14 118 11 [1,3,9,0,7,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6db5ca4a0524e44831468a41852082902),(417,p 0x6d75494a04a4e44731458841842082102),(417,p 0x32a9294863182108),(1666,p 0x175494a4318c)] ?_
  decide +kernel

theorem step53043 : Forces 14 118 12 [1,3,9,0,7,0,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step53044 : Forces 14 118 12 [1,3,9,11,7,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step53045 : Forces 14 118 12 [1,3,9,0,7,11,5,0,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step53046 : Forces 14 118 12 [1,3,9,0,7,0,5,11,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step162328 : Forces 14 118 15 [1,3,9,0,7,0,5,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162329 : Forces 14 118 15 [1,3,9,14,7,0,5,0,10,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step162330 : Forces 14 118 15 [1,3,9,0,7,14,5,0,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step174341 : Forces 14 118 16 [1,3,9,0,7,0,5,14,10,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174342 : Forces 14 118 16 [1,3,9,15,7,0,5,14,10,11,0,6,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step181148 : Forces 14 118 17 [1,3,9,0,7,15,5,14,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181149 : Forces 14 118 17 [1,3,9,16,7,15,5,14,10,11,0,6,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step181150 : Forces 14 118 17 [1,3,9,0,7,15,5,14,10,11,16,6,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step174343 : Forces 14 118 16 [1,3,9,0,7,15,5,14,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step181148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174344 : Forces 14 118 16 [1,3,9,0,7,0,5,14,10,11,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step162331 : Forces 14 118 15 [1,3,9,0,7,0,5,14,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step174341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174342⟩, True.intro⟩, step174343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174345 : Forces 14 118 16 [1,3,9,0,7,0,5,0,10,11,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step174346 : Forces 14 118 16 [1,3,9,15,7,0,5,0,10,11,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step174347 : Forces 14 118 16 [1,3,9,0,7,15,5,0,10,11,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step174348 : Forces 14 118 16 [1,3,9,0,7,0,5,15,10,11,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step162332 : Forces 14 118 15 [1,3,9,0,7,0,5,0,10,11,14,6,2] [] Required := by
  refine splitGap ?_ step174345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174346⟩, True.intro⟩, step174347⟩, True.intro⟩, step174348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135755 : Forces 14 118 14 [1,3,9,0,7,0,5,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step162328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162329⟩, True.intro⟩, step162330⟩, True.intro⟩, step162331⟩, True.intro⟩, True.intro⟩, step162332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92488 : Forces 14 118 13 [1,3,9,0,7,0,5,0,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135755
  decide +kernel

theorem step53047 : Forces 14 118 12 [1,3,9,0,7,0,5,0,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92488
  decide +kernel

theorem step162333 : Forces 14 118 15 [1,3,9,0,7,0,5,0,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step162334 : Forces 14 118 15 [1,3,9,14,7,0,5,0,10,0,11,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4c83143988),(715,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step162335 : Forces 14 118 15 [1,3,9,0,7,14,5,0,10,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162336 : Forces 14 118 15 [1,3,9,0,7,0,5,14,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step174349 : Forces 14 118 16 [1,3,9,0,7,0,5,0,10,14,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step174350 : Forces 14 118 16 [1,3,9,15,7,0,5,0,10,14,11,6,2] [] Required := by
  refine collision 2 5 9 12 31 ?_
  decide +kernel

theorem step181151 : Forces 14 118 17 [1,3,9,0,7,15,5,0,10,14,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181152 : Forces 14 118 17 [1,3,9,16,7,15,5,0,10,14,11,6,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step181153 : Forces 14 118 17 [1,3,9,0,7,15,5,16,10,14,11,6,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step174351 : Forces 14 118 16 [1,3,9,0,7,15,5,0,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step181151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174352 : Forces 14 118 16 [1,3,9,0,7,0,5,15,10,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step162337 : Forces 14 118 15 [1,3,9,0,7,0,5,0,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step174349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174350⟩, True.intro⟩, step174351⟩, True.intro⟩, step174352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135756 : Forces 14 118 14 [1,3,9,0,7,0,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step162333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162334⟩, True.intro⟩, step162335⟩, True.intro⟩, step162336⟩, True.intro⟩, step162337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92489 : Forces 14 118 13 [1,3,9,0,7,0,5,0,10,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step135756
  decide +kernel

theorem step53048 : Forces 14 118 12 [1,3,9,0,7,0,5,0,10,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step92489
  decide +kernel

theorem step28778 : Forces 14 118 11 [1,3,9,0,7,0,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53044⟩, True.intro⟩, step53045⟩, True.intro⟩, step53046⟩, True.intro⟩, step53047⟩, step53048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53049 : Forces 14 118 12 [1,3,9,0,7,0,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step53050 : Forces 14 118 12 [1,3,9,11,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step53051 : Forces 14 118 12 [1,3,9,0,7,11,5,0,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step53052 : Forces 14 118 12 [1,3,9,0,7,0,5,11,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step162338 : Forces 14 118 15 [1,3,9,0,7,0,5,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162339 : Forces 14 118 15 [1,3,9,14,7,0,5,0,11,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step162340 : Forces 14 118 15 [1,3,9,0,7,14,5,0,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step174353 : Forces 14 118 16 [1,3,9,0,7,0,5,14,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174354 : Forces 14 118 16 [1,3,9,15,7,0,5,14,11,10,0,6,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step181154 : Forces 14 118 17 [1,3,9,0,7,15,5,14,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181155 : Forces 14 118 17 [1,3,9,16,7,15,5,14,11,10,0,6,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step181156 : Forces 14 118 17 [1,3,9,0,7,15,5,14,11,10,16,6,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step174355 : Forces 14 118 16 [1,3,9,0,7,15,5,14,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step181154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174356 : Forces 14 118 16 [1,3,9,0,7,0,5,14,11,10,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step162341 : Forces 14 118 15 [1,3,9,0,7,0,5,14,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step174353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174354⟩, True.intro⟩, step174355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174357 : Forces 14 118 16 [1,3,9,0,7,0,5,0,11,10,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step174358 : Forces 14 118 16 [1,3,9,15,7,0,5,0,11,10,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step174359 : Forces 14 118 16 [1,3,9,0,7,15,5,0,11,10,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step174360 : Forces 14 118 16 [1,3,9,0,7,0,5,15,11,10,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step162342 : Forces 14 118 15 [1,3,9,0,7,0,5,0,11,10,14,6,2] [] Required := by
  refine splitGap ?_ step174357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174358⟩, True.intro⟩, step174359⟩, True.intro⟩, step174360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135757 : Forces 14 118 14 [1,3,9,0,7,0,5,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step162338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162339⟩, True.intro⟩, step162340⟩, True.intro⟩, step162341⟩, True.intro⟩, True.intro⟩, step162342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92490 : Forces 14 118 13 [1,3,9,0,7,0,5,0,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135757
  decide +kernel

theorem step53053 : Forces 14 118 12 [1,3,9,0,7,0,5,0,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92490
  decide +kernel

theorem step53054 : Forces 14 118 12 [1,3,9,0,7,0,5,0,0,10,11,6,2] [] Required := by
  refine priced 9998 [(588,p 0xbaa4a0e44731458a41852082902),(588,p 0xaa6420e3c731458841842082102),(2353,p 0x2689083873182108)] ?_
  decide +kernel

theorem step28779 : Forces 14 118 11 [1,3,9,0,7,0,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53050⟩, True.intro⟩, step53051⟩, True.intro⟩, step53052⟩, step53053⟩, True.intro⟩, step53054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28780 : Forces 14 118 11 [1,3,9,0,7,0,5,0,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step15363 : Forces 14 118 10 [1,3,9,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28775⟩, True.intro⟩, step28776⟩, True.intro⟩, step28777⟩, step28778⟩, step28779⟩, step28780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28781 : Forces 14 118 11 [1,3,0,9,7,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28782 : Forces 14 118 11 [1,3,10,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step28783 : Forces 14 118 11 [1,3,0,9,7,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28784 : Forces 14 118 11 [1,3,0,9,7,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step28785 : Forces 14 118 11 [1,3,0,9,7,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step28786 : Forces 14 118 11 [1,3,0,9,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 10002 [(429,p 0x6cd5a8daa520e4c831441882c518828c2),(500,p 0x6cd5a8daa520e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c418820c2),(72,p 0x6cd5a8aaa4a0e44831439882c418820c2),(214,p 0xb5ac4210)] ?_
  decide +kernel

theorem step28787 : Forces 14 118 11 [1,3,0,9,7,0,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step15364 : Forces 14 118 10 [1,3,0,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28782⟩, True.intro⟩, True.intro⟩, step28783⟩, True.intro⟩, step28784⟩, step28785⟩, step28786⟩, step28787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28788 : Forces 14 118 11 [1,3,0,0,7,9,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step28789 : Forces 14 118 11 [1,3,10,0,7,9,5,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step28790 : Forces 14 118 11 [1,3,0,10,7,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28791 : Forces 14 118 11 [1,3,0,0,7,9,5,10,0,0,0,6,2] [] Required := by
  refine priced 10005 [(108,p 0x6db6cd4a06a4e2d261492933c718838c2),(537,p 0x36dae5250292712930f2c518828c2),(108,p 0x1b6d5292812938f24418820c2),(967,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step53055 : Forces 14 118 12 [1,3,0,0,7,9,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53056 : Forces 14 118 12 [1,3,11,0,7,9,5,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step53057 : Forces 14 118 12 [1,3,0,11,7,9,5,0,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step53058 : Forces 14 118 12 [1,3,0,0,7,9,5,11,10,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step53059 : Forces 14 118 12 [1,3,0,0,7,9,5,0,10,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step92491 : Forces 14 118 13 [1,3,0,0,7,9,5,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92492 : Forces 14 118 13 [1,3,12,0,7,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step92493 : Forces 14 118 13 [1,3,0,12,7,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92494 : Forces 14 118 13 [1,3,0,0,7,9,5,12,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92495 : Forces 14 118 13 [1,3,0,0,7,9,5,0,10,12,11,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2a520e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step53060 : Forces 14 118 12 [1,3,0,0,7,9,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step92491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92492⟩, step92493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92494⟩, True.intro⟩, step92495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28792 : Forces 14 118 11 [1,3,0,0,7,9,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53056⟩, step53057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53058⟩, True.intro⟩, step53059⟩, step53060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53061 : Forces 14 118 12 [1,3,0,0,7,9,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53062 : Forces 14 118 12 [1,3,11,0,7,9,5,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step53063 : Forces 14 118 12 [1,3,0,11,7,9,5,0,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step53064 : Forces 14 118 12 [1,3,0,0,7,9,5,11,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step53065 : Forces 14 118 12 [1,3,0,0,7,9,5,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step53066 : Forces 14 118 12 [1,3,0,0,7,9,5,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step28793 : Forces 14 118 11 [1,3,0,0,7,9,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53062⟩, step53063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53064⟩, step53065⟩, True.intro⟩, step53066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28794 : Forces 14 118 11 [1,3,0,0,7,9,5,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step15365 : Forces 14 118 10 [1,3,0,0,7,9,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28789⟩, step28790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28791⟩, step28792⟩, step28793⟩, step28794⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
