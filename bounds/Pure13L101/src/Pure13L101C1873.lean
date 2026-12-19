import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93942 : Forces 13 101 10 [3,1,0,0,0,8,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step93943 : Forces 13 101 10 [3,1,9,0,0,8,6,0,0,0,2,5] [] Required := by
  refine priced 10000 [(1000,p 0x32ca64a0e21061e68841842082102),(333,p 0x32ba64a0e21061e68841842082102),(667,p 0x194d321071a2908),(333,p 0x154d321071a2108),(334,p 0x1321081a2108)] ?_
  decide +kernel

theorem step157905 : Forces 13 101 11 [3,1,0,9,0,8,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157906 : Forces 13 101 11 [3,1,10,9,0,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241006 : Forces 13 101 12 [3,1,0,9,10,8,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step241007 : Forces 13 101 12 [3,1,11,9,10,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step336524 : Forces 13 101 13 [3,1,0,9,10,8,6,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336525 : Forces 13 101 13 [3,1,12,9,10,8,6,11,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step397419 : Forces 13 101 14 [3,1,0,9,10,8,6,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397420 : Forces 13 101 14 [3,1,13,9,10,8,6,11,12,0,2,5] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step397421 : Forces 13 101 14 [3,1,0,9,10,8,6,11,12,13,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step336526 : Forces 13 101 13 [3,1,0,9,10,8,6,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step397419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336527 : Forces 13 101 13 [3,1,0,9,10,8,6,11,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241008 : Forces 13 101 12 [3,1,0,9,10,8,6,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step336524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336526⟩, step336527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336528 : Forces 13 101 13 [3,1,0,9,10,8,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336529 : Forces 13 101 13 [3,1,12,9,10,8,6,0,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336530 : Forces 13 101 13 [3,1,0,9,10,8,6,12,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336531 : Forces 13 101 13 [3,1,0,9,10,8,6,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241009 : Forces 13 101 12 [3,1,0,9,10,8,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336530⟩, True.intro⟩, step336531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241010 : Forces 13 101 12 [3,1,0,9,10,8,6,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157907 : Forces 13 101 11 [3,1,0,9,10,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step241006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241008⟩, step241009⟩, step241010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241011 : Forces 13 101 12 [3,1,0,9,0,8,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241012 : Forces 13 101 12 [3,1,11,9,0,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336532 : Forces 13 101 13 [3,1,0,9,11,8,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336533 : Forces 13 101 13 [3,1,12,9,11,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336534 : Forces 13 101 13 [3,1,0,9,11,8,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336535 : Forces 13 101 13 [3,1,0,9,11,8,6,10,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241013 : Forces 13 101 12 [3,1,0,9,11,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336534⟩, step336535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336536 : Forces 13 101 13 [3,1,0,9,0,8,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336537 : Forces 13 101 13 [3,1,12,9,0,8,6,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step336538 : Forces 13 101 13 [3,1,0,9,12,8,6,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336539 : Forces 13 101 13 [3,1,0,9,0,8,6,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241014 : Forces 13 101 12 [3,1,0,9,0,8,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336537⟩, True.intro⟩, step336538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336540 : Forces 13 101 13 [3,1,0,9,0,8,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336541 : Forces 13 101 13 [3,1,12,9,0,8,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443435 : Forces 13 101 16 [3,1,0,9,12,8,6,10,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443436 : Forces 13 101 16 [3,1,15,9,12,8,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step443437 : Forces 13 101 16 [3,1,0,9,12,8,6,10,15,11,2,5] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step429650 : Forces 13 101 15 [3,1,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step443435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397422 : Forces 13 101 14 [3,1,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step429650
  decide +kernel

theorem step336542 : Forces 13 101 13 [3,1,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397422
  decide +kernel

theorem step336543 : Forces 13 101 13 [3,1,0,9,0,8,6,10,12,11,2,5] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step241015 : Forces 13 101 12 [3,1,0,9,0,8,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336541⟩, True.intro⟩, step336542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157908 : Forces 13 101 11 [3,1,0,9,0,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step241011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241012⟩, True.intro⟩, step241013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241014⟩, step241015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241016 : Forces 13 101 12 [3,1,0,9,0,8,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241017 : Forces 13 101 12 [3,1,11,9,0,8,6,0,10,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336544 : Forces 13 101 13 [3,1,0,9,11,8,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336545 : Forces 13 101 13 [3,1,12,9,11,8,6,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step336546 : Forces 13 101 13 [3,1,0,9,11,8,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336547 : Forces 13 101 13 [3,1,0,9,11,8,6,0,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241018 : Forces 13 101 12 [3,1,0,9,11,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336546⟩, True.intro⟩, step336547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336548 : Forces 13 101 13 [3,1,0,9,0,8,6,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336549 : Forces 13 101 13 [3,1,12,9,0,8,6,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step336550 : Forces 13 101 13 [3,1,0,9,12,8,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336551 : Forces 13 101 13 [3,1,0,9,0,8,6,11,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241019 : Forces 13 101 12 [3,1,0,9,0,8,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336549⟩, True.intro⟩, step336550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241020 : Forces 13 101 12 [3,1,0,9,0,8,6,0,10,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157909 : Forces 13 101 11 [3,1,0,9,0,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step241016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241017⟩, True.intro⟩, step241018⟩, True.intro⟩, True.intro⟩, step241019⟩, True.intro⟩, step241020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157910 : Forces 13 101 11 [3,1,0,9,0,8,6,0,0,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step93944 : Forces 13 101 10 [3,1,0,9,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157906⟩, True.intro⟩, step157907⟩, True.intro⟩, True.intro⟩, step157908⟩, step157909⟩, step157910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157911 : Forces 13 101 11 [3,1,0,0,9,8,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157912 : Forces 13 101 11 [3,1,10,0,9,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241021 : Forces 13 101 12 [3,1,0,10,9,8,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step241022 : Forces 13 101 12 [3,1,11,10,9,8,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step241023 : Forces 13 101 12 [3,1,0,10,9,8,6,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step336552 : Forces 13 101 13 [3,1,0,10,9,8,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336553 : Forces 13 101 13 [3,1,12,10,9,8,6,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step336554 : Forces 13 101 13 [3,1,0,10,9,8,6,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step336555 : Forces 13 101 13 [3,1,0,10,9,8,6,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241024 : Forces 13 101 12 [3,1,0,10,9,8,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336554⟩, True.intro⟩, step336555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241025 : Forces 13 101 12 [3,1,0,10,9,8,6,0,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c24418820c2),(1,p 0x9a2420e1c318818c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step157913 : Forces 13 101 11 [3,1,0,10,9,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step241021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241023⟩, step241024⟩, step241025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241026 : Forces 13 101 12 [3,1,0,0,9,8,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241027 : Forces 13 101 12 [3,1,11,0,9,8,6,10,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step336556 : Forces 13 101 13 [3,1,0,11,9,8,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336557 : Forces 13 101 13 [3,1,12,11,9,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336558 : Forces 13 101 13 [3,1,0,11,9,8,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336559 : Forces 13 101 13 [3,1,0,11,9,8,6,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241028 : Forces 13 101 12 [3,1,0,11,9,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336558⟩, step336559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336560 : Forces 13 101 13 [3,1,0,0,9,8,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336561 : Forces 13 101 13 [3,1,12,0,9,8,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336562 : Forces 13 101 13 [3,1,0,12,9,8,6,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336563 : Forces 13 101 13 [3,1,0,0,9,8,6,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241029 : Forces 13 101 12 [3,1,0,0,9,8,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336561⟩, step336562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241030 : Forces 13 101 12 [3,1,0,0,9,8,6,10,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157914 : Forces 13 101 11 [3,1,0,0,9,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step241026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241027⟩, step241028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241029⟩, step241030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241031 : Forces 13 101 12 [3,1,0,0,9,8,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step241032 : Forces 13 101 12 [3,1,11,0,9,8,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step336564 : Forces 13 101 13 [3,1,0,11,9,8,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336565 : Forces 13 101 13 [3,1,12,11,9,8,6,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step336566 : Forces 13 101 13 [3,1,0,11,9,8,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336567 : Forces 13 101 13 [3,1,0,11,9,8,6,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241033 : Forces 13 101 12 [3,1,0,11,9,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336566⟩, True.intro⟩, step336567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241034 : Forces 13 101 12 [3,1,0,0,9,8,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step241035 : Forces 13 101 12 [3,1,0,0,9,8,6,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157915 : Forces 13 101 11 [3,1,0,0,9,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step241031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241032⟩, step241033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241034⟩, True.intro⟩, step241035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157916 : Forces 13 101 11 [3,1,0,0,9,8,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step93945 : Forces 13 101 10 [3,1,0,0,9,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157912⟩, step157913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157914⟩, step157915⟩, step157916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157917 : Forces 13 101 11 [3,1,0,0,0,8,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157918 : Forces 13 101 11 [3,1,10,0,0,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241036 : Forces 13 101 12 [3,1,0,10,0,8,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241037 : Forces 13 101 12 [3,1,11,10,0,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336568 : Forces 13 101 13 [3,1,0,10,11,8,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336569 : Forces 13 101 13 [3,1,12,10,11,8,6,9,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336570 : Forces 13 101 13 [3,1,0,10,11,8,6,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336571 : Forces 13 101 13 [3,1,0,10,11,8,6,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241038 : Forces 13 101 12 [3,1,0,10,11,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336570⟩, step336571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336572 : Forces 13 101 13 [3,1,0,10,0,8,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336573 : Forces 13 101 13 [3,1,12,10,0,8,6,9,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step336574 : Forces 13 101 13 [3,1,0,10,12,8,6,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336575 : Forces 13 101 13 [3,1,0,10,0,8,6,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241039 : Forces 13 101 12 [3,1,0,10,0,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336573⟩, True.intro⟩, step336574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241040 : Forces 13 101 12 [3,1,0,10,0,8,6,9,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x4a5214a50e18c4),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step157919 : Forces 13 101 11 [3,1,0,10,0,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step241036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241037⟩, True.intro⟩, step241038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241039⟩, step241040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241041 : Forces 13 101 12 [3,1,0,0,10,8,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241042 : Forces 13 101 12 [3,1,11,0,10,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336576 : Forces 13 101 13 [3,1,0,11,10,8,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336577 : Forces 13 101 13 [3,1,12,11,10,8,6,9,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step336578 : Forces 13 101 13 [3,1,0,11,10,8,6,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336579 : Forces 13 101 13 [3,1,0,11,10,8,6,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241043 : Forces 13 101 12 [3,1,0,11,10,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336578⟩, step336579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336580 : Forces 13 101 13 [3,1,0,0,10,8,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336581 : Forces 13 101 13 [3,1,12,0,10,8,6,9,11,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step397423 : Forces 13 101 14 [3,1,0,12,10,8,6,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397424 : Forces 13 101 14 [3,1,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step397425 : Forces 13 101 14 [3,1,0,12,10,8,6,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336582 : Forces 13 101 13 [3,1,0,12,10,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step397423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336583 : Forces 13 101 13 [3,1,0,0,10,8,6,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241044 : Forces 13 101 12 [3,1,0,0,10,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336581⟩, step336582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241045 : Forces 13 101 12 [3,1,0,0,10,8,6,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157920 : Forces 13 101 11 [3,1,0,0,10,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step241041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241042⟩, step241043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241044⟩, step241045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241046 : Forces 13 101 12 [3,1,0,0,0,8,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241047 : Forces 13 101 12 [3,1,11,0,0,8,6,9,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336584 : Forces 13 101 13 [3,1,0,11,0,8,6,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336585 : Forces 13 101 13 [3,1,12,11,0,8,6,9,10,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step336586 : Forces 13 101 13 [3,1,0,11,12,8,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336587 : Forces 13 101 13 [3,1,0,11,0,8,6,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241048 : Forces 13 101 12 [3,1,0,11,0,8,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step336584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336585⟩, True.intro⟩, step336586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241049 : Forces 13 101 12 [3,1,0,0,11,8,6,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241050 : Forces 13 101 12 [3,1,0,0,0,8,6,9,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step157921 : Forces 13 101 11 [3,1,0,0,0,8,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step241046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241047⟩, step241048⟩, step241049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157922 : Forces 13 101 11 [3,1,0,0,0,8,6,9,0,10,2,5] [] Required := by
  refine priced 2 [(1,p 0x25291648e18c4),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step93946 : Forces 13 101 10 [3,1,0,0,0,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157918⟩, step157919⟩, step157920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157921⟩, step157922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157923 : Forces 13 101 11 [3,1,0,0,0,8,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157924 : Forces 13 101 11 [3,1,10,0,0,8,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241051 : Forces 13 101 12 [3,1,0,10,0,8,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241052 : Forces 13 101 12 [3,1,11,10,0,8,6,0,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336588 : Forces 13 101 13 [3,1,0,10,11,8,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336589 : Forces 13 101 13 [3,1,12,10,11,8,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336590 : Forces 13 101 13 [3,1,0,10,11,8,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336591 : Forces 13 101 13 [3,1,0,10,11,8,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241053 : Forces 13 101 12 [3,1,0,10,11,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336590⟩, True.intro⟩, step336591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336592 : Forces 13 101 13 [3,1,0,10,0,8,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336593 : Forces 13 101 13 [3,1,12,10,0,8,6,11,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step336594 : Forces 13 101 13 [3,1,0,10,12,8,6,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336595 : Forces 13 101 13 [3,1,0,10,0,8,6,11,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241054 : Forces 13 101 12 [3,1,0,10,0,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336593⟩, True.intro⟩, step336594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241055 : Forces 13 101 12 [3,1,0,10,0,8,6,0,9,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157925 : Forces 13 101 11 [3,1,0,10,0,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step241051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241052⟩, True.intro⟩, step241053⟩, True.intro⟩, True.intro⟩, step241054⟩, True.intro⟩, step241055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241056 : Forces 13 101 12 [3,1,0,0,10,8,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step241057 : Forces 13 101 12 [3,1,11,0,10,8,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step336596 : Forces 13 101 13 [3,1,0,11,10,8,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336597 : Forces 13 101 13 [3,1,12,11,10,8,6,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step336598 : Forces 13 101 13 [3,1,0,11,10,8,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336599 : Forces 13 101 13 [3,1,0,11,10,8,6,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241058 : Forces 13 101 12 [3,1,0,11,10,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336598⟩, True.intro⟩, step336599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336600 : Forces 13 101 13 [3,1,0,0,10,8,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336601 : Forces 13 101 13 [3,1,12,0,10,8,6,11,9,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step397426 : Forces 13 101 14 [3,1,0,12,10,8,6,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397427 : Forces 13 101 14 [3,1,13,12,10,8,6,11,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step397428 : Forces 13 101 14 [3,1,0,12,10,8,6,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336602 : Forces 13 101 13 [3,1,0,12,10,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step397426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336603 : Forces 13 101 13 [3,1,0,0,10,8,6,11,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step241059 : Forces 13 101 12 [3,1,0,0,10,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336601⟩, step336602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241060 : Forces 13 101 12 [3,1,0,0,10,8,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157926 : Forces 13 101 11 [3,1,0,0,10,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step241056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241057⟩, step241058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241059⟩, True.intro⟩, step241060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241061 : Forces 13 101 12 [3,1,0,0,0,8,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241062 : Forces 13 101 12 [3,1,11,0,0,8,6,10,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336604 : Forces 13 101 13 [3,1,0,11,0,8,6,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336605 : Forces 13 101 13 [3,1,12,11,0,8,6,10,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397429 : Forces 13 101 14 [3,1,0,11,12,8,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397430 : Forces 13 101 14 [3,1,13,11,12,8,6,10,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step397431 : Forces 13 101 14 [3,1,0,11,12,8,6,10,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336606 : Forces 13 101 13 [3,1,0,11,12,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336607 : Forces 13 101 13 [3,1,0,11,0,8,6,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241063 : Forces 13 101 12 [3,1,0,11,0,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336605⟩, True.intro⟩, step336606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241064 : Forces 13 101 12 [3,1,0,0,11,8,6,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241065 : Forces 13 101 12 [3,1,0,0,0,8,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step157927 : Forces 13 101 11 [3,1,0,0,0,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step241061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241062⟩, step241063⟩, step241064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157928 : Forces 13 101 11 [3,1,0,0,0,8,6,0,9,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93947 : Forces 13 101 10 [3,1,0,0,0,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157924⟩, step157925⟩, step157926⟩, True.intro⟩, True.intro⟩, step157927⟩, True.intro⟩, step157928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93948 : Forces 13 101 10 [3,1,0,0,0,8,6,0,0,9,2,5] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x4d121071a48e18c4),(1,p 0x132108162108)] ?_
  decide +kernel

theorem step45793 : Forces 13 101 9 [3,1,0,0,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93943⟩, step93944⟩, step93945⟩, True.intro⟩, True.intro⟩, step93946⟩, step93947⟩, step93948⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
