import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32504 : Forces 13 101 9 [1,3,0,6,0,7,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step32505 : Forces 13 101 9 [1,3,8,6,0,7,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step69430 : Forces 13 101 10 [1,3,0,6,8,7,5,0,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb2c928389418420a2c518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0xcb29a6420e1c318818c2)] ?_
  decide +kernel

theorem step69431 : Forces 13 101 10 [1,3,9,6,8,7,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69432 : Forces 13 101 10 [1,3,0,6,8,7,5,9,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step69433 : Forces 13 101 10 [1,3,0,6,8,7,5,0,9,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step126532 : Forces 13 101 11 [1,3,0,6,8,7,5,0,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126533 : Forces 13 101 11 [1,3,10,6,8,7,5,0,0,9,0,2] [] Required := by
  refine collision 0 4 4 7 20 ?_
  decide +kernel

theorem step126534 : Forces 13 101 11 [1,3,0,6,8,7,5,10,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126535 : Forces 13 101 11 [1,3,0,6,8,7,5,0,10,9,0,2] [] Required := by
  refine priced 10000 [(222,p 0x19316a18b499310714830a4144a083c718838c2),(667,p 0xc98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126536 : Forces 13 101 11 [1,3,0,6,8,7,5,0,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69434 : Forces 13 101 10 [1,3,0,6,8,7,5,0,0,9,0,2] [] Required := by
  refine splitGap ?_ step126532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126534⟩, step126535⟩, True.intro⟩, step126536⟩, True.intro⟩
  decide +kernel

theorem step126537 : Forces 13 101 11 [1,3,0,6,8,7,5,0,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step126538 : Forces 13 101 11 [1,3,10,6,8,7,5,0,0,0,9,2] [] Required := by
  refine collision 0 4 4 7 20 ?_
  decide +kernel

theorem step126539 : Forces 13 101 11 [1,3,0,6,8,7,5,10,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126540 : Forces 13 101 11 [1,3,0,6,8,7,5,0,10,0,9,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a499290714830941442083c718838c2),(666,p 0xa5284210),(2000,p 0x5294)] ?_
  decide +kernel

theorem step126541 : Forces 13 101 11 [1,3,0,6,8,7,5,0,0,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step69435 : Forces 13 101 10 [1,3,0,6,8,7,5,0,0,0,9,2] [] Required := by
  refine splitGap ?_ step126537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126539⟩, step126540⟩, step126541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32506 : Forces 13 101 9 [1,3,0,6,8,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step69430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69432⟩, step69433⟩, step69434⟩, step69435⟩, True.intro⟩
  decide +kernel

theorem step69436 : Forces 13 101 10 [1,3,0,6,0,7,5,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69437 : Forces 13 101 10 [1,3,9,6,0,7,5,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step69438 : Forces 13 101 10 [1,3,0,6,9,7,5,8,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69439 : Forces 13 101 10 [1,3,0,6,0,7,5,8,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step126542 : Forces 13 101 11 [1,3,0,6,0,7,5,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126543 : Forces 13 101 11 [1,3,10,6,0,7,5,8,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126544 : Forces 13 101 11 [1,3,0,6,10,7,5,8,0,9,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126545 : Forces 13 101 11 [1,3,0,6,0,7,5,8,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126546 : Forces 13 101 11 [1,3,0,6,0,7,5,8,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69440 : Forces 13 101 10 [1,3,0,6,0,7,5,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step126542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126543⟩, True.intro⟩, step126544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126545⟩, True.intro⟩, step126546⟩, True.intro⟩
  decide +kernel

theorem step126547 : Forces 13 101 11 [1,3,0,6,0,7,5,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step126548 : Forces 13 101 11 [1,3,10,6,0,7,5,8,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126549 : Forces 13 101 11 [1,3,0,6,10,7,5,8,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step414642 : Forces 13 101 15 [1,3,0,6,0,7,5,8,10,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414643 : Forces 13 101 15 [1,3,14,6,0,7,5,8,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414644 : Forces 13 101 15 [1,3,0,6,14,7,5,8,10,0,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step414645 : Forces 13 101 15 [1,3,0,6,0,7,5,8,10,14,9,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step370116 : Forces 13 101 14 [1,3,0,6,0,7,5,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step414642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414643⟩, True.intro⟩, step414644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291039 : Forces 13 101 13 [1,3,0,6,0,7,5,8,10,0,9,2] [] Required := by
  refine advance 6 8 ?_ step370116
  decide +kernel

theorem step200809 : Forces 13 101 12 [1,3,0,6,0,7,5,8,10,0,9,2] [] Required := by
  refine advance 5 7 ?_ step291039
  decide +kernel

theorem step126550 : Forces 13 101 11 [1,3,0,6,0,7,5,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200809
  decide +kernel

theorem step414646 : Forces 13 101 15 [1,3,0,6,0,7,5,8,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414647 : Forces 13 101 15 [1,3,14,6,0,7,5,8,0,10,9,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step414648 : Forces 13 101 15 [1,3,0,6,14,7,5,8,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step436602 : Forces 13 101 16 [1,3,0,6,0,7,5,8,14,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436603 : Forces 13 101 16 [1,3,15,6,0,7,5,8,14,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step436604 : Forces 13 101 16 [1,3,0,6,15,7,5,8,14,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step414649 : Forces 13 101 15 [1,3,0,6,0,7,5,8,14,10,9,2] [] Required := by
  refine splitGap ?_ step436602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436603⟩, True.intro⟩, step436604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370117 : Forces 13 101 14 [1,3,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step414646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414647⟩, True.intro⟩, step414648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291040 : Forces 13 101 13 [1,3,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step370117
  decide +kernel

theorem step200810 : Forces 13 101 12 [1,3,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step291040
  decide +kernel

theorem step126551 : Forces 13 101 11 [1,3,0,6,0,7,5,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200810
  decide +kernel

theorem step69441 : Forces 13 101 10 [1,3,0,6,0,7,5,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step126547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126548⟩, True.intro⟩, step126549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126550⟩, step126551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32507 : Forces 13 101 9 [1,3,0,6,0,7,5,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step69436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69437⟩, True.intro⟩, step69438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69439⟩, step69440⟩, step69441⟩, True.intro⟩
  decide +kernel

theorem step69442 : Forces 13 101 10 [1,3,0,6,0,7,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69443 : Forces 13 101 10 [1,3,9,6,0,7,5,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69444 : Forces 13 101 10 [1,3,0,6,9,7,5,0,8,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step69445 : Forces 13 101 10 [1,3,0,6,0,7,5,9,8,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69446 : Forces 13 101 10 [1,3,0,6,0,7,5,0,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126552 : Forces 13 101 11 [1,3,0,6,0,7,5,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step126553 : Forces 13 101 11 [1,3,10,6,0,7,5,0,8,0,9,2] [] Required := by
  refine priced 5 [(1,p 0x19294926420e21061e3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step370118 : Forces 13 101 14 [1,3,0,6,10,7,5,0,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370119 : Forces 13 101 14 [1,3,13,6,10,7,5,0,8,0,9,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step370120 : Forces 13 101 14 [1,3,0,6,10,7,5,13,8,0,9,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step370121 : Forces 13 101 14 [1,3,0,6,10,7,5,0,8,13,9,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step291041 : Forces 13 101 13 [1,3,0,6,10,7,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step370118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370120⟩, True.intro⟩, step370121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200811 : Forces 13 101 12 [1,3,0,6,10,7,5,0,8,0,9,2] [] Required := by
  refine advance 5 7 ?_ step291041
  decide +kernel

theorem step126554 : Forces 13 101 11 [1,3,0,6,10,7,5,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200811
  decide +kernel

theorem step370122 : Forces 13 101 14 [1,3,0,6,0,7,5,10,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370123 : Forces 13 101 14 [1,3,13,6,0,7,5,10,8,0,9,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step370124 : Forces 13 101 14 [1,3,0,6,13,7,5,10,8,0,9,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step370125 : Forces 13 101 14 [1,3,0,6,0,7,5,10,8,13,9,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step291042 : Forces 13 101 13 [1,3,0,6,0,7,5,10,8,0,9,2] [] Required := by
  refine splitGap ?_ step370122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370123⟩, True.intro⟩, step370124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200812 : Forces 13 101 12 [1,3,0,6,0,7,5,10,8,0,9,2] [] Required := by
  refine advance 5 7 ?_ step291042
  decide +kernel

theorem step126555 : Forces 13 101 11 [1,3,0,6,0,7,5,10,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200812
  decide +kernel

theorem step370126 : Forces 13 101 14 [1,3,0,6,0,7,5,0,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370127 : Forces 13 101 14 [1,3,13,6,0,7,5,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step370128 : Forces 13 101 14 [1,3,0,6,13,7,5,0,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step370129 : Forces 13 101 14 [1,3,0,6,0,7,5,13,8,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step291043 : Forces 13 101 13 [1,3,0,6,0,7,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step370126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370127⟩, True.intro⟩, step370128⟩, True.intro⟩, True.intro⟩, step370129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200813 : Forces 13 101 12 [1,3,0,6,0,7,5,0,8,10,9,2] [] Required := by
  refine advance 5 7 ?_ step291043
  decide +kernel

theorem step126556 : Forces 13 101 11 [1,3,0,6,0,7,5,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200813
  decide +kernel

theorem step69447 : Forces 13 101 10 [1,3,0,6,0,7,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step126552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126553⟩, True.intro⟩, step126554⟩, True.intro⟩, True.intro⟩, step126555⟩, True.intro⟩, step126556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32508 : Forces 13 101 9 [1,3,0,6,0,7,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69443⟩, True.intro⟩, step69444⟩, True.intro⟩, True.intro⟩, step69445⟩, True.intro⟩, step69446⟩, step69447⟩, True.intro⟩
  decide +kernel

theorem step69448 : Forces 13 101 10 [1,3,0,6,0,7,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69449 : Forces 13 101 10 [1,3,9,6,0,7,5,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126557 : Forces 13 101 11 [1,3,0,6,9,7,5,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126558 : Forces 13 101 11 [1,3,10,6,9,7,5,0,0,8,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step126559 : Forces 13 101 11 [1,3,0,6,9,7,5,10,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step200814 : Forces 13 101 12 [1,3,0,6,9,7,5,0,10,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200815 : Forces 13 101 12 [1,3,11,6,9,7,5,0,10,8,0,2] [] Required := by
  refine collision 0 4 4 7 21 ?_
  decide +kernel

theorem step200816 : Forces 13 101 12 [1,3,0,6,9,7,5,11,10,8,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200817 : Forces 13 101 12 [1,3,0,6,9,7,5,0,10,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step126560 : Forces 13 101 11 [1,3,0,6,9,7,5,0,10,8,0,2] [] Required := by
  refine splitGap ?_ step200814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200816⟩, True.intro⟩, True.intro⟩, step200817⟩, True.intro⟩
  decide +kernel

theorem step126561 : Forces 13 101 11 [1,3,0,6,9,7,5,0,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69450 : Forces 13 101 10 [1,3,0,6,9,7,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step126557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126559⟩, step126560⟩, True.intro⟩, step126561⟩, True.intro⟩
  decide +kernel

theorem step126562 : Forces 13 101 11 [1,3,0,6,0,7,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126563 : Forces 13 101 11 [1,3,10,6,0,7,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step126564 : Forces 13 101 11 [1,3,0,6,10,7,5,9,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126565 : Forces 13 101 11 [1,3,0,6,0,7,5,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126566 : Forces 13 101 11 [1,3,0,6,0,7,5,9,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69451 : Forces 13 101 10 [1,3,0,6,0,7,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step126562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126563⟩, True.intro⟩, step126564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126565⟩, True.intro⟩, step126566⟩, True.intro⟩
  decide +kernel

theorem step69452 : Forces 13 101 10 [1,3,0,6,0,7,5,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126567 : Forces 13 101 11 [1,3,0,6,0,7,5,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126568 : Forces 13 101 11 [1,3,10,6,0,7,5,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step126569 : Forces 13 101 11 [1,3,0,6,10,7,5,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step370130 : Forces 13 101 14 [1,3,0,6,0,7,5,10,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370131 : Forces 13 101 14 [1,3,13,6,0,7,5,10,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370132 : Forces 13 101 14 [1,3,0,6,13,7,5,10,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414650 : Forces 13 101 15 [1,3,0,6,0,7,5,10,13,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414651 : Forces 13 101 15 [1,3,14,6,0,7,5,10,13,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414652 : Forces 13 101 15 [1,3,0,6,14,7,5,10,13,8,9,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step370133 : Forces 13 101 14 [1,3,0,6,0,7,5,10,13,8,9,2] [] Required := by
  refine splitGap ?_ step414650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414651⟩, True.intro⟩, step414652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291044 : Forces 13 101 13 [1,3,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step370130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370131⟩, True.intro⟩, step370132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200818 : Forces 13 101 12 [1,3,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step291044
  decide +kernel

theorem step126570 : Forces 13 101 11 [1,3,0,6,0,7,5,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200818
  decide +kernel

theorem step370134 : Forces 13 101 14 [1,3,0,6,0,7,5,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370135 : Forces 13 101 14 [1,3,13,6,0,7,5,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370136 : Forces 13 101 14 [1,3,0,6,13,7,5,0,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step370137 : Forces 13 101 14 [1,3,0,6,0,7,5,13,10,8,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step291045 : Forces 13 101 13 [1,3,0,6,0,7,5,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step370134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370135⟩, True.intro⟩, step370136⟩, True.intro⟩, True.intro⟩, step370137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200819 : Forces 13 101 12 [1,3,0,6,0,7,5,0,10,8,9,2] [] Required := by
  refine advance 5 7 ?_ step291045
  decide +kernel

theorem step126571 : Forces 13 101 11 [1,3,0,6,0,7,5,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200819
  decide +kernel

theorem step69453 : Forces 13 101 10 [1,3,0,6,0,7,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step126567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126568⟩, True.intro⟩, step126569⟩, True.intro⟩, True.intro⟩, step126570⟩, step126571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32509 : Forces 13 101 9 [1,3,0,6,0,7,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69449⟩, True.intro⟩, step69450⟩, True.intro⟩, True.intro⟩, step69451⟩, step69452⟩, True.intro⟩, step69453⟩, True.intro⟩
  decide +kernel

theorem step69454 : Forces 13 101 10 [1,3,0,6,0,7,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69455 : Forces 13 101 10 [1,3,9,6,0,7,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step200820 : Forces 13 101 12 [1,3,0,6,9,7,5,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200821 : Forces 13 101 12 [1,3,11,6,9,7,5,0,0,0,8,2] [] Required := by
  refine collision 0 4 4 7 21 ?_
  decide +kernel

theorem step200822 : Forces 13 101 12 [1,3,0,6,9,7,5,11,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step370138 : Forces 13 101 14 [1,3,0,6,9,7,5,0,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370139 : Forces 13 101 14 [1,3,13,6,9,7,5,0,11,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step370140 : Forces 13 101 14 [1,3,0,6,9,7,5,13,11,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step370141 : Forces 13 101 14 [1,3,0,6,9,7,5,0,11,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step291046 : Forces 13 101 13 [1,3,0,6,9,7,5,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step370138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370140⟩, True.intro⟩, step370141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200823 : Forces 13 101 12 [1,3,0,6,9,7,5,0,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291046
  decide +kernel

theorem step200824 : Forces 13 101 12 [1,3,0,6,9,7,5,0,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step126572 : Forces 13 101 11 [1,3,0,6,9,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step200820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200822⟩, step200823⟩, step200824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69456 : Forces 13 101 10 [1,3,0,6,9,7,5,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126572
  decide +kernel

theorem step200825 : Forces 13 101 12 [1,3,0,6,0,7,5,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200826 : Forces 13 101 12 [1,3,11,6,0,7,5,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step370142 : Forces 13 101 14 [1,3,0,6,11,7,5,9,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370143 : Forces 13 101 14 [1,3,13,6,11,7,5,9,0,0,8,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step370144 : Forces 13 101 14 [1,3,0,6,11,7,5,9,13,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step370145 : Forces 13 101 14 [1,3,0,6,11,7,5,9,0,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291047 : Forces 13 101 13 [1,3,0,6,11,7,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step370142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370144⟩, step370145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200827 : Forces 13 101 12 [1,3,0,6,11,7,5,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291047
  decide +kernel

theorem step370146 : Forces 13 101 14 [1,3,0,6,0,7,5,9,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370147 : Forces 13 101 14 [1,3,13,6,0,7,5,9,11,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x1929491e2948)] ?_
  decide +kernel

theorem step370148 : Forces 13 101 14 [1,3,0,6,13,7,5,9,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step370149 : Forces 13 101 14 [1,3,0,6,0,7,5,9,11,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step291048 : Forces 13 101 13 [1,3,0,6,0,7,5,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step370146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370147⟩, True.intro⟩, step370148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200828 : Forces 13 101 12 [1,3,0,6,0,7,5,9,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291048
  decide +kernel

theorem step200829 : Forces 13 101 12 [1,3,0,6,0,7,5,9,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step126573 : Forces 13 101 11 [1,3,0,6,0,7,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step200825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200826⟩, True.intro⟩, step200827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200828⟩, step200829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69457 : Forces 13 101 10 [1,3,0,6,0,7,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126573
  decide +kernel

theorem step200830 : Forces 13 101 12 [1,3,0,6,0,7,5,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200831 : Forces 13 101 12 [1,3,11,6,0,7,5,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step370150 : Forces 13 101 14 [1,3,0,6,11,7,5,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370151 : Forces 13 101 14 [1,3,13,6,11,7,5,0,9,0,8,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step370152 : Forces 13 101 14 [1,3,0,6,11,7,5,13,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370153 : Forces 13 101 14 [1,3,0,6,11,7,5,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291049 : Forces 13 101 13 [1,3,0,6,11,7,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step370150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370152⟩, True.intro⟩, step370153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200832 : Forces 13 101 12 [1,3,0,6,11,7,5,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291049
  decide +kernel

theorem step370154 : Forces 13 101 14 [1,3,0,6,0,7,5,11,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370155 : Forces 13 101 14 [1,3,13,6,0,7,5,11,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step370156 : Forces 13 101 14 [1,3,0,6,13,7,5,11,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step370157 : Forces 13 101 14 [1,3,0,6,0,7,5,11,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291050 : Forces 13 101 13 [1,3,0,6,0,7,5,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step370154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370155⟩, True.intro⟩, step370156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200833 : Forces 13 101 12 [1,3,0,6,0,7,5,11,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291050
  decide +kernel

theorem step370158 : Forces 13 101 14 [1,3,0,6,0,7,5,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370159 : Forces 13 101 14 [1,3,13,6,0,7,5,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step370160 : Forces 13 101 14 [1,3,0,6,13,7,5,0,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step414653 : Forces 13 101 15 [1,3,0,6,0,7,5,13,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414654 : Forces 13 101 15 [1,3,14,6,0,7,5,13,9,11,8,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step414655 : Forces 13 101 15 [1,3,0,6,14,7,5,13,9,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370161 : Forces 13 101 14 [1,3,0,6,0,7,5,13,9,11,8,2] [] Required := by
  refine splitGap ?_ step414653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414654⟩, True.intro⟩, step414655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291051 : Forces 13 101 13 [1,3,0,6,0,7,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step370158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370159⟩, True.intro⟩, step370160⟩, True.intro⟩, True.intro⟩, step370161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200834 : Forces 13 101 12 [1,3,0,6,0,7,5,0,9,11,8,2] [] Required := by
  refine advance 5 7 ?_ step291051
  decide +kernel

theorem step126574 : Forces 13 101 11 [1,3,0,6,0,7,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step200830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200831⟩, True.intro⟩, step200832⟩, True.intro⟩, True.intro⟩, step200833⟩, True.intro⟩, step200834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69458 : Forces 13 101 10 [1,3,0,6,0,7,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126574
  decide +kernel

theorem step200835 : Forces 13 101 12 [1,3,0,6,0,7,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200836 : Forces 13 101 12 [1,3,11,6,0,7,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200837 : Forces 13 101 12 [1,3,0,6,11,7,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step370162 : Forces 13 101 14 [1,3,0,6,0,7,5,11,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370163 : Forces 13 101 14 [1,3,13,6,0,7,5,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370164 : Forces 13 101 14 [1,3,0,6,13,7,5,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414656 : Forces 13 101 15 [1,3,0,6,0,7,5,11,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414657 : Forces 13 101 15 [1,3,14,6,0,7,5,11,13,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414658 : Forces 13 101 15 [1,3,0,6,14,7,5,11,13,9,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step370165 : Forces 13 101 14 [1,3,0,6,0,7,5,11,13,9,8,2] [] Required := by
  refine splitGap ?_ step414656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414657⟩, True.intro⟩, step414658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291052 : Forces 13 101 13 [1,3,0,6,0,7,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step370162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370163⟩, True.intro⟩, step370164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200838 : Forces 13 101 12 [1,3,0,6,0,7,5,11,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step291052
  decide +kernel

theorem step370166 : Forces 13 101 14 [1,3,0,6,0,7,5,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370167 : Forces 13 101 14 [1,3,13,6,0,7,5,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370168 : Forces 13 101 14 [1,3,0,6,13,7,5,0,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414659 : Forces 13 101 15 [1,3,0,6,0,7,5,13,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414660 : Forces 13 101 15 [1,3,14,6,0,7,5,13,11,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414661 : Forces 13 101 15 [1,3,0,6,14,7,5,13,11,9,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step370169 : Forces 13 101 14 [1,3,0,6,0,7,5,13,11,9,8,2] [] Required := by
  refine splitGap ?_ step414659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414660⟩, True.intro⟩, step414661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291053 : Forces 13 101 13 [1,3,0,6,0,7,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step370166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370167⟩, True.intro⟩, step370168⟩, True.intro⟩, True.intro⟩, step370169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200839 : Forces 13 101 12 [1,3,0,6,0,7,5,0,11,9,8,2] [] Required := by
  refine advance 5 7 ?_ step291053
  decide +kernel

theorem step126575 : Forces 13 101 11 [1,3,0,6,0,7,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step200835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200836⟩, True.intro⟩, step200837⟩, True.intro⟩, True.intro⟩, step200838⟩, step200839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69459 : Forces 13 101 10 [1,3,0,6,0,7,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126575
  decide +kernel

theorem step32510 : Forces 13 101 9 [1,3,0,6,0,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69455⟩, True.intro⟩, step69456⟩, True.intro⟩, True.intro⟩, step69457⟩, step69458⟩, step69459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14518 : Forces 13 101 8 [1,3,0,6,0,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32505⟩, True.intro⟩, step32506⟩, True.intro⟩, True.intro⟩, step32507⟩, step32508⟩, step32509⟩, step32510⟩, True.intro⟩
  decide +kernel

end Pure13L101
