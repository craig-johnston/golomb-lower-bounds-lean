import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46283 : Forces 13 101 9 [3,1,0,0,0,5,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46284 : Forces 13 101 9 [3,1,8,0,0,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159292 : Forces 13 101 11 [3,1,0,8,0,5,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159293 : Forces 13 101 11 [3,1,10,8,0,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step339141 : Forces 13 101 13 [3,1,0,8,10,5,6,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step339142 : Forces 13 101 13 [3,1,12,8,10,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step339143 : Forces 13 101 13 [3,1,0,8,10,5,6,12,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step398523 : Forces 13 101 14 [3,1,0,8,10,5,6,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398524 : Forces 13 101 14 [3,1,13,8,10,5,6,0,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step398525 : Forces 13 101 14 [3,1,0,8,10,5,6,13,12,0,7,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step430072 : Forces 13 101 15 [3,1,0,8,10,5,6,0,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430073 : Forces 13 101 15 [3,1,14,8,10,5,6,0,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step430074 : Forces 13 101 15 [3,1,0,8,10,5,6,14,12,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step398526 : Forces 13 101 14 [3,1,0,8,10,5,6,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step430072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339144 : Forces 13 101 13 [3,1,0,8,10,5,6,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step398523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398525⟩, True.intro⟩, step398526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339145 : Forces 13 101 13 [3,1,0,8,10,5,6,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step243287 : Forces 13 101 12 [3,1,0,8,10,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step339141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339143⟩, step339144⟩, step339145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159294 : Forces 13 101 11 [3,1,0,8,10,5,6,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243287
  decide +kernel

theorem step339146 : Forces 13 101 13 [3,1,0,8,0,5,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step339147 : Forces 13 101 13 [3,1,12,8,0,5,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step398527 : Forces 13 101 14 [3,1,0,8,12,5,6,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398528 : Forces 13 101 14 [3,1,13,8,12,5,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step398529 : Forces 13 101 14 [3,1,0,8,12,5,6,10,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step398530 : Forces 13 101 14 [3,1,0,8,12,5,6,10,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step339148 : Forces 13 101 13 [3,1,0,8,12,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step398527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398529⟩, step398530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398531 : Forces 13 101 14 [3,1,0,8,0,5,6,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398532 : Forces 13 101 14 [3,1,13,8,0,5,6,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step398533 : Forces 13 101 14 [3,1,0,8,13,5,6,10,12,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step398534 : Forces 13 101 14 [3,1,0,8,0,5,6,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step339149 : Forces 13 101 13 [3,1,0,8,0,5,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step398531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398532⟩, True.intro⟩, step398533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339150 : Forces 13 101 13 [3,1,0,8,0,5,6,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step243288 : Forces 13 101 12 [3,1,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step339146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339147⟩, True.intro⟩, step339148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339149⟩, step339150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159295 : Forces 13 101 11 [3,1,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243288
  decide +kernel

theorem step339151 : Forces 13 101 13 [3,1,0,8,0,5,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step339152 : Forces 13 101 13 [3,1,12,8,0,5,6,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step398535 : Forces 13 101 14 [3,1,0,8,12,5,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398536 : Forces 13 101 14 [3,1,13,8,12,5,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step398537 : Forces 13 101 14 [3,1,0,8,12,5,6,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step398538 : Forces 13 101 14 [3,1,0,8,12,5,6,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step339153 : Forces 13 101 13 [3,1,0,8,12,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step398535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398537⟩, True.intro⟩, step398538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398539 : Forces 13 101 14 [3,1,0,8,0,5,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398540 : Forces 13 101 14 [3,1,13,8,0,5,6,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step398541 : Forces 13 101 14 [3,1,0,8,13,5,6,12,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398542 : Forces 13 101 14 [3,1,0,8,0,5,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step339154 : Forces 13 101 13 [3,1,0,8,0,5,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step398539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398540⟩, True.intro⟩, step398541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398543 : Forces 13 101 14 [3,1,0,8,0,5,6,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398544 : Forces 13 101 14 [3,1,13,8,0,5,6,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step398545 : Forces 13 101 14 [3,1,0,8,13,5,6,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step398546 : Forces 13 101 14 [3,1,0,8,0,5,6,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339155 : Forces 13 101 13 [3,1,0,8,0,5,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step398543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398544⟩, True.intro⟩, step398545⟩, True.intro⟩, True.intro⟩, step398546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243289 : Forces 13 101 12 [3,1,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step339151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339152⟩, True.intro⟩, step339153⟩, True.intro⟩, True.intro⟩, step339154⟩, True.intro⟩, step339155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159296 : Forces 13 101 11 [3,1,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243289
  decide +kernel

theorem step339156 : Forces 13 101 13 [3,1,0,8,0,5,6,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step339157 : Forces 13 101 13 [3,1,12,8,0,5,6,0,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step339158 : Forces 13 101 13 [3,1,0,8,12,5,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step398547 : Forces 13 101 14 [3,1,0,8,0,5,6,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398548 : Forces 13 101 14 [3,1,13,8,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398549 : Forces 13 101 14 [3,1,0,8,13,5,6,12,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398550 : Forces 13 101 14 [3,1,0,8,0,5,6,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step339159 : Forces 13 101 13 [3,1,0,8,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step398547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398548⟩, True.intro⟩, step398549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398551 : Forces 13 101 14 [3,1,0,8,0,5,6,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398552 : Forces 13 101 14 [3,1,13,8,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430075 : Forces 13 101 15 [3,1,0,8,13,5,6,0,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430076 : Forces 13 101 15 [3,1,14,8,13,5,6,0,12,10,7,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step430077 : Forces 13 101 15 [3,1,0,8,13,5,6,14,12,10,7,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step398553 : Forces 13 101 14 [3,1,0,8,13,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step430075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398554 : Forces 13 101 14 [3,1,0,8,0,5,6,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step339160 : Forces 13 101 13 [3,1,0,8,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step398551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398552⟩, True.intro⟩, step398553⟩, True.intro⟩, True.intro⟩, step398554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243290 : Forces 13 101 12 [3,1,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step339156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339157⟩, True.intro⟩, step339158⟩, True.intro⟩, True.intro⟩, step339159⟩, step339160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159297 : Forces 13 101 11 [3,1,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step243290
  decide +kernel

theorem step94955 : Forces 13 101 10 [3,1,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159293⟩, True.intro⟩, step159294⟩, True.intro⟩, True.intro⟩, step159295⟩, step159296⟩, step159297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46285 : Forces 13 101 9 [3,1,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94955
  decide +kernel

theorem step159298 : Forces 13 101 11 [3,1,0,0,8,5,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159299 : Forces 13 101 11 [3,1,10,0,8,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159300 : Forces 13 101 11 [3,1,0,10,8,5,6,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step159301 : Forces 13 101 11 [3,1,0,0,8,5,6,10,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2),(834,p 0x4a52)] ?_
  decide +kernel

theorem step339161 : Forces 13 101 13 [3,1,0,0,8,5,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339162 : Forces 13 101 13 [3,1,12,0,8,5,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step430078 : Forces 13 101 15 [3,1,0,12,8,5,6,0,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step430079 : Forces 13 101 15 [3,1,14,12,8,5,6,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step430080 : Forces 13 101 15 [3,1,0,12,8,5,6,14,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step430081 : Forces 13 101 15 [3,1,0,12,8,5,6,0,10,14,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step398555 : Forces 13 101 14 [3,1,0,12,8,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step430078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430080⟩, True.intro⟩, step430081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339163 : Forces 13 101 13 [3,1,0,12,8,5,6,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step398555
  decide +kernel

theorem step430082 : Forces 13 101 15 [3,1,0,0,8,5,6,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step430083 : Forces 13 101 15 [3,1,14,0,8,5,6,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430084 : Forces 13 101 15 [3,1,0,14,8,5,6,12,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step430085 : Forces 13 101 15 [3,1,0,0,8,5,6,12,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step398556 : Forces 13 101 14 [3,1,0,0,8,5,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step430082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430083⟩, step430084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339164 : Forces 13 101 13 [3,1,0,0,8,5,6,12,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step398556
  decide +kernel

theorem step339165 : Forces 13 101 13 [3,1,0,0,8,5,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step243291 : Forces 13 101 12 [3,1,0,0,8,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step339161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339162⟩, step339163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339164⟩, True.intro⟩, step339165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159302 : Forces 13 101 11 [3,1,0,0,8,5,6,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243291
  decide +kernel

theorem step159303 : Forces 13 101 11 [3,1,0,0,8,5,6,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step94956 : Forces 13 101 10 [3,1,0,0,8,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159299⟩, step159300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159301⟩, step159302⟩, step159303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46286 : Forces 13 101 9 [3,1,0,0,8,5,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94956
  decide +kernel

theorem step159304 : Forces 13 101 11 [3,1,0,0,0,5,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step159305 : Forces 13 101 11 [3,1,10,0,0,5,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step339166 : Forces 13 101 13 [3,1,0,10,0,5,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step339167 : Forces 13 101 13 [3,1,12,10,0,5,6,8,0,0,7,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c314a)] ?_
  decide +kernel

theorem step398557 : Forces 13 101 14 [3,1,0,10,12,5,6,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398558 : Forces 13 101 14 [3,1,13,10,12,5,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step398559 : Forces 13 101 14 [3,1,0,10,12,5,6,8,13,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step398560 : Forces 13 101 14 [3,1,0,10,12,5,6,8,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step339168 : Forces 13 101 13 [3,1,0,10,12,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step398557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398559⟩, step398560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398561 : Forces 13 101 14 [3,1,0,10,0,5,6,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398562 : Forces 13 101 14 [3,1,13,10,0,5,6,8,12,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step398563 : Forces 13 101 14 [3,1,0,10,13,5,6,8,12,0,7,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step398564 : Forces 13 101 14 [3,1,0,10,0,5,6,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step339169 : Forces 13 101 13 [3,1,0,10,0,5,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step398561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398562⟩, True.intro⟩, step398563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339170 : Forces 13 101 13 [3,1,0,10,0,5,6,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step243292 : Forces 13 101 12 [3,1,0,10,0,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step339166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339167⟩, True.intro⟩, step339168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339169⟩, step339170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159306 : Forces 13 101 11 [3,1,0,10,0,5,6,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243292
  decide +kernel

theorem step159307 : Forces 13 101 11 [3,1,0,0,10,5,6,8,0,0,7,2] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step159308 : Forces 13 101 11 [3,1,0,0,0,5,6,8,10,0,7,2] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3262923cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step159309 : Forces 13 101 11 [3,1,0,0,0,5,6,8,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step94957 : Forces 13 101 10 [3,1,0,0,0,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159305⟩, step159306⟩, step159307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159308⟩, step159309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46287 : Forces 13 101 9 [3,1,0,0,0,5,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94957
  decide +kernel

theorem step159310 : Forces 13 101 11 [3,1,0,0,0,5,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step159311 : Forces 13 101 11 [3,1,10,0,0,5,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step339171 : Forces 13 101 13 [3,1,0,10,0,5,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step339172 : Forces 13 101 13 [3,1,12,10,0,5,6,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step398565 : Forces 13 101 14 [3,1,0,10,12,5,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398566 : Forces 13 101 14 [3,1,13,10,12,5,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step398567 : Forces 13 101 14 [3,1,0,10,12,5,6,13,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step398568 : Forces 13 101 14 [3,1,0,10,12,5,6,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step339173 : Forces 13 101 13 [3,1,0,10,12,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step398565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398567⟩, True.intro⟩, step398568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398569 : Forces 13 101 14 [3,1,0,10,0,5,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398570 : Forces 13 101 14 [3,1,13,10,0,5,6,12,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step398571 : Forces 13 101 14 [3,1,0,10,13,5,6,12,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398572 : Forces 13 101 14 [3,1,0,10,0,5,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step339174 : Forces 13 101 13 [3,1,0,10,0,5,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step398569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398570⟩, True.intro⟩, step398571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398573 : Forces 13 101 14 [3,1,0,10,0,5,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398574 : Forces 13 101 14 [3,1,13,10,0,5,6,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step430086 : Forces 13 101 15 [3,1,0,10,13,5,6,0,8,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430087 : Forces 13 101 15 [3,1,14,10,13,5,6,0,8,12,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step430088 : Forces 13 101 15 [3,1,0,10,13,5,6,14,8,12,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step398575 : Forces 13 101 14 [3,1,0,10,13,5,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step430086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398576 : Forces 13 101 14 [3,1,0,10,0,5,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339175 : Forces 13 101 13 [3,1,0,10,0,5,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step398573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398574⟩, True.intro⟩, step398575⟩, True.intro⟩, True.intro⟩, step398576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243293 : Forces 13 101 12 [3,1,0,10,0,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step339171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339172⟩, True.intro⟩, step339173⟩, True.intro⟩, True.intro⟩, step339174⟩, True.intro⟩, step339175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159312 : Forces 13 101 11 [3,1,0,10,0,5,6,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243293
  decide +kernel

theorem step339176 : Forces 13 101 13 [3,1,0,0,10,5,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339177 : Forces 13 101 13 [3,1,12,0,10,5,6,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398577 : Forces 13 101 14 [3,1,0,12,10,5,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398578 : Forces 13 101 14 [3,1,13,12,10,5,6,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step398579 : Forces 13 101 14 [3,1,0,12,10,5,6,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step398580 : Forces 13 101 14 [3,1,0,12,10,5,6,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step339178 : Forces 13 101 13 [3,1,0,12,10,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step398577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398579⟩, True.intro⟩, step398580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398581 : Forces 13 101 14 [3,1,0,0,10,5,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398582 : Forces 13 101 14 [3,1,13,0,10,5,6,12,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step398583 : Forces 13 101 14 [3,1,0,13,10,5,6,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step398584 : Forces 13 101 14 [3,1,0,0,10,5,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step339179 : Forces 13 101 13 [3,1,0,0,10,5,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step398581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398582⟩, step398583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339180 : Forces 13 101 13 [3,1,0,0,10,5,6,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step243294 : Forces 13 101 12 [3,1,0,0,10,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step339176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339177⟩, step339178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339179⟩, True.intro⟩, step339180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159313 : Forces 13 101 11 [3,1,0,0,10,5,6,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step243294
  decide +kernel

theorem step159314 : Forces 13 101 11 [3,1,0,0,0,5,6,10,8,0,7,2] [] Required := by
  refine priced 9999 [(741,p 0x64c524529044f24418820c2),(370,p 0x64c524529044d24418820c2),(370,p 0x325a923cd24418820c2),(371,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step339181 : Forces 13 101 13 [3,1,0,0,0,5,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step339182 : Forces 13 101 13 [3,1,12,0,0,5,6,0,8,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x1121071a2108)] ?_
  decide +kernel

theorem step398585 : Forces 13 101 14 [3,1,0,12,0,5,6,0,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398586 : Forces 13 101 14 [3,1,13,12,0,5,6,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398587 : Forces 13 101 14 [3,1,0,12,13,5,6,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step398588 : Forces 13 101 14 [3,1,0,12,0,5,6,13,8,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step339183 : Forces 13 101 13 [3,1,0,12,0,5,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step398585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398586⟩, True.intro⟩, step398587⟩, True.intro⟩, True.intro⟩, step398588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339184 : Forces 13 101 13 [3,1,0,0,12,5,6,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step339185 : Forces 13 101 13 [3,1,0,0,0,5,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243295 : Forces 13 101 12 [3,1,0,0,0,5,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step339181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339182⟩, step339183⟩, step339184⟩, True.intro⟩, True.intro⟩, step339185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159315 : Forces 13 101 11 [3,1,0,0,0,5,6,0,8,10,7,2] [] Required := by
  refine advance 5 7 ?_ step243295
  decide +kernel

theorem step94958 : Forces 13 101 10 [3,1,0,0,0,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159311⟩, step159312⟩, step159313⟩, True.intro⟩, True.intro⟩, step159314⟩, True.intro⟩, step159315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46288 : Forces 13 101 9 [3,1,0,0,0,5,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94958
  decide +kernel

theorem step159316 : Forces 13 101 11 [3,1,0,0,0,5,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step159317 : Forces 13 101 11 [3,1,10,0,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step339186 : Forces 13 101 13 [3,1,0,10,0,5,6,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step339187 : Forces 13 101 13 [3,1,12,10,0,5,6,0,0,8,7,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step339188 : Forces 13 101 13 [3,1,0,10,12,5,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398589 : Forces 13 101 14 [3,1,0,10,0,5,6,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398590 : Forces 13 101 14 [3,1,13,10,0,5,6,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398591 : Forces 13 101 14 [3,1,0,10,13,5,6,12,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430089 : Forces 13 101 15 [3,1,0,10,0,5,6,12,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430090 : Forces 13 101 15 [3,1,14,10,0,5,6,12,13,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430091 : Forces 13 101 15 [3,1,0,10,14,5,6,12,13,8,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step398592 : Forces 13 101 14 [3,1,0,10,0,5,6,12,13,8,7,2] [] Required := by
  refine splitGap ?_ step430089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430090⟩, True.intro⟩, step430091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339189 : Forces 13 101 13 [3,1,0,10,0,5,6,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step398589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398590⟩, True.intro⟩, step398591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398593 : Forces 13 101 14 [3,1,0,10,0,5,6,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398594 : Forces 13 101 14 [3,1,13,10,0,5,6,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430092 : Forces 13 101 15 [3,1,0,10,13,5,6,0,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430093 : Forces 13 101 15 [3,1,14,10,13,5,6,0,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430094 : Forces 13 101 15 [3,1,0,10,13,5,6,14,12,8,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step398595 : Forces 13 101 14 [3,1,0,10,13,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step430092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430095 : Forces 13 101 15 [3,1,0,10,0,5,6,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430096 : Forces 13 101 15 [3,1,14,10,0,5,6,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430097 : Forces 13 101 15 [3,1,0,10,14,5,6,13,12,8,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step398596 : Forces 13 101 14 [3,1,0,10,0,5,6,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step430095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430096⟩, True.intro⟩, step430097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339190 : Forces 13 101 13 [3,1,0,10,0,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step398593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398594⟩, True.intro⟩, step398595⟩, True.intro⟩, True.intro⟩, step398596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243296 : Forces 13 101 12 [3,1,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step339186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339187⟩, True.intro⟩, step339188⟩, True.intro⟩, True.intro⟩, step339189⟩, step339190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159318 : Forces 13 101 11 [3,1,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step243296
  decide +kernel

theorem step159319 : Forces 13 101 11 [3,1,0,0,10,5,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159320 : Forces 13 101 11 [3,1,0,0,0,5,6,10,0,8,7,2] [] Required := by
  refine priced 9999 [(256,p 0xc98940a49c524c44f24418820c2),(1282,p 0x2a4a503cb1c318818c2),(1539,p 0x52523491c318818c2),(4102,p 0x2108)] ?_
  decide +kernel

theorem step339191 : Forces 13 101 13 [3,1,0,0,0,5,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step339192 : Forces 13 101 13 [3,1,12,0,0,5,6,0,10,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x1121071a2108)] ?_
  decide +kernel

theorem step398597 : Forces 13 101 14 [3,1,0,12,0,5,6,0,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398598 : Forces 13 101 14 [3,1,13,12,0,5,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398599 : Forces 13 101 14 [3,1,0,12,13,5,6,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step398600 : Forces 13 101 14 [3,1,0,12,0,5,6,13,10,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step339193 : Forces 13 101 13 [3,1,0,12,0,5,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step398597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398598⟩, True.intro⟩, step398599⟩, True.intro⟩, True.intro⟩, step398600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339194 : Forces 13 101 13 [3,1,0,0,12,5,6,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339195 : Forces 13 101 13 [3,1,0,0,0,5,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243297 : Forces 13 101 12 [3,1,0,0,0,5,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step339191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339192⟩, step339193⟩, step339194⟩, True.intro⟩, True.intro⟩, step339195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159321 : Forces 13 101 11 [3,1,0,0,0,5,6,0,10,8,7,2] [] Required := by
  refine advance 5 7 ?_ step243297
  decide +kernel

theorem step94959 : Forces 13 101 10 [3,1,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159317⟩, step159318⟩, step159319⟩, True.intro⟩, True.intro⟩, step159320⟩, step159321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46289 : Forces 13 101 9 [3,1,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94959
  decide +kernel

theorem step20314 : Forces 13 101 8 [3,1,0,0,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46284⟩, step46285⟩, step46286⟩, True.intro⟩, True.intro⟩, step46287⟩, step46288⟩, step46289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20315 : Forces 13 101 8 [3,1,0,0,0,5,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step94960 : Forces 13 101 10 [3,1,7,0,0,5,0,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step94961 : Forces 13 101 10 [3,1,7,9,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step94962 : Forces 13 101 10 [3,1,7,0,9,5,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(735,p 0x65964c4a0a92730839478c41862083102),(294,p 0xcaa4a524473982108),(147,p 0x32a92948739c2108),(1471,p 0x195494a439ce),(147,p 0x64a52839ce)] ?_
  decide +kernel

theorem step94963 : Forces 13 101 10 [3,1,7,0,0,5,9,6,0,0,0,2] [] Required := by
  refine priced 10007 [(216,p 0x65964c4a0524e29262689041882083902),(258,p 0x65954a4a04a4e25261e58841842082102),(431,p 0x1965525281a58841842082102),(259,p 0x1965525281a48841842082102),(733,p 0x195d525281a2108),(689,p 0x195d325281a2108)] ?_
  decide +kernel

theorem step94964 : Forces 13 101 10 [3,1,7,0,0,5,0,6,9,0,0,2] [] Required := by
  refine priced 10002 [(149,p 0x659314918a41524e62678c41862083102),(148,p 0x659314918a41524e62268c41862082902),(941,p 0x659294914a41320e61a58841842082102),(198,p 0x32c94a49120e61a2108),(1534,p 0x3252941ce71a2108)] ?_
  decide +kernel

theorem step94965 : Forces 13 101 10 [3,1,7,0,0,5,0,6,0,9,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98941524e62268c41862083102),(1,p 0x64c5a8a94941120e61e58841842082102),(1,p 0x3262d45494a0890730d24420c2104),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step94966 : Forces 13 101 10 [3,1,7,0,0,5,0,6,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step46290 : Forces 13 101 9 [3,1,7,0,0,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step94960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94961⟩, step94962⟩, True.intro⟩, step94963⟩, True.intro⟩, step94964⟩, step94965⟩, step94966⟩, True.intro⟩
  decide +kernel

theorem step20316 : Forces 13 101 8 [3,1,7,0,0,5,0,6,0,0,0,2] [] Required := by
  refine advance 1 3 ?_ step46290
  decide +kernel

end Pure13L101
