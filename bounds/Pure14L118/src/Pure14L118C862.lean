import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39282 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75012 : Forces 14 118 12 [1,6,10,0,9,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75013 : Forces 14 118 12 [1,6,10,11,9,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step122500 : Forces 14 118 13 [1,6,10,0,9,11,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122501 : Forces 14 118 13 [1,6,10,12,9,11,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x1b356a36a94838a418420a),(333,p 0xd9ab51554941c420c),(333,p 0xd9ab5154c841c420c)] ?_
  decide +kernel

theorem step122502 : Forces 14 118 13 [1,6,10,0,9,11,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122503 : Forces 14 118 13 [1,6,10,0,9,11,4,0,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122504 : Forces 14 118 13 [1,6,10,0,9,11,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75014 : Forces 14 118 12 [1,6,10,0,9,11,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122502⟩, step122503⟩, True.intro⟩, step122504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122505 : Forces 14 118 13 [1,6,10,0,9,0,4,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122506 : Forces 14 118 13 [1,6,10,12,9,0,4,11,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122507 : Forces 14 118 13 [1,6,10,0,9,12,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155443 : Forces 14 118 14 [1,6,10,0,9,0,4,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155444 : Forces 14 118 14 [1,6,10,13,9,0,4,11,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step155445 : Forces 14 118 14 [1,6,10,0,9,13,4,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step155446 : Forces 14 118 14 [1,6,10,0,9,0,4,11,12,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122508 : Forces 14 118 13 [1,6,10,0,9,0,4,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155444⟩, True.intro⟩, step155445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122509 : Forces 14 118 13 [1,6,10,0,9,0,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75015 : Forces 14 118 12 [1,6,10,0,9,0,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122506⟩, True.intro⟩, step122507⟩, True.intro⟩, True.intro⟩, step122508⟩, True.intro⟩, step122509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122510 : Forces 14 118 13 [1,6,10,0,9,0,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122511 : Forces 14 118 13 [1,6,10,12,9,0,4,0,11,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122512 : Forces 14 118 13 [1,6,10,0,9,12,4,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122513 : Forces 14 118 13 [1,6,10,0,9,0,4,12,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122514 : Forces 14 118 13 [1,6,10,0,9,0,4,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75016 : Forces 14 118 12 [1,6,10,0,9,0,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122511⟩, True.intro⟩, step122512⟩, True.intro⟩, step122513⟩, True.intro⟩, True.intro⟩, step122514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75017 : Forces 14 118 12 [1,6,10,0,9,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39283 : Forces 14 118 11 [1,6,10,0,9,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75013⟩, True.intro⟩, step75014⟩, True.intro⟩, step75015⟩, step75016⟩, True.intro⟩, step75017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39284 : Forces 14 118 11 [1,6,0,10,9,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step75018 : Forces 14 118 12 [1,6,0,0,9,10,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step122515 : Forces 14 118 13 [1,6,11,0,9,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122516 : Forces 14 118 13 [1,6,11,12,9,10,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155447 : Forces 14 118 14 [1,6,11,0,9,10,4,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155448 : Forces 14 118 14 [1,6,11,13,9,10,4,12,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step179488 : Forces 14 118 16 [1,6,11,0,9,10,4,12,13,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179489 : Forces 14 118 16 [1,6,11,15,9,10,4,12,13,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step179490 : Forces 14 118 16 [1,6,11,0,9,10,4,12,13,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step171110 : Forces 14 118 15 [1,6,11,0,9,10,4,12,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step179488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155449 : Forces 14 118 14 [1,6,11,0,9,10,4,12,13,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step171110
  decide +kernel

theorem step155450 : Forces 14 118 14 [1,6,11,0,9,10,4,12,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122517 : Forces 14 118 13 [1,6,11,0,9,10,4,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step155447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155449⟩, True.intro⟩, step155450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155451 : Forces 14 118 14 [1,6,11,0,9,10,4,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155452 : Forces 14 118 14 [1,6,11,13,9,10,4,0,12,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step155453 : Forces 14 118 14 [1,6,11,0,9,10,4,13,12,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155454 : Forces 14 118 14 [1,6,11,0,9,10,4,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122518 : Forces 14 118 13 [1,6,11,0,9,10,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155453⟩, True.intro⟩, True.intro⟩, step155454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122519 : Forces 14 118 13 [1,6,11,0,9,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75019 : Forces 14 118 12 [1,6,11,0,9,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122517⟩, step122518⟩, True.intro⟩, step122519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75020 : Forces 14 118 12 [1,6,0,11,9,10,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step122520 : Forces 14 118 13 [1,6,0,0,9,10,4,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step122521 : Forces 14 118 13 [1,6,12,0,9,10,4,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step122522 : Forces 14 118 13 [1,6,0,12,9,10,4,11,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122523 : Forces 14 118 13 [1,6,0,0,9,10,4,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step122524 : Forces 14 118 13 [1,6,0,0,9,10,4,11,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75021 : Forces 14 118 12 [1,6,0,0,9,10,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122521⟩, step122522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122523⟩, True.intro⟩, step122524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75022 : Forces 14 118 12 [1,6,0,0,9,10,4,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step75023 : Forces 14 118 12 [1,6,0,0,9,10,4,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39285 : Forces 14 118 11 [1,6,0,0,9,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75019⟩, step75020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75021⟩, step75022⟩, True.intro⟩, step75023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75024 : Forces 14 118 12 [1,6,0,0,9,0,4,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122525 : Forces 14 118 13 [1,6,11,0,9,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122526 : Forces 14 118 13 [1,6,11,12,9,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step155455 : Forces 14 118 14 [1,6,11,0,9,12,4,10,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155456 : Forces 14 118 14 [1,6,11,13,9,12,4,10,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step155457 : Forces 14 118 14 [1,6,11,0,9,12,4,10,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155458 : Forces 14 118 14 [1,6,11,0,9,12,4,10,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122527 : Forces 14 118 13 [1,6,11,0,9,12,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step155455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155457⟩, True.intro⟩, step155458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155459 : Forces 14 118 14 [1,6,11,0,9,0,4,10,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155460 : Forces 14 118 14 [1,6,11,13,9,0,4,10,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step155461 : Forces 14 118 14 [1,6,11,0,9,13,4,10,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step155462 : Forces 14 118 14 [1,6,11,0,9,0,4,10,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122528 : Forces 14 118 13 [1,6,11,0,9,0,4,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155460⟩, True.intro⟩, step155461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122529 : Forces 14 118 13 [1,6,11,0,9,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75025 : Forces 14 118 12 [1,6,11,0,9,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122526⟩, True.intro⟩, step122527⟩, True.intro⟩, True.intro⟩, step122528⟩, True.intro⟩, step122529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122530 : Forces 14 118 13 [1,6,0,11,9,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122531 : Forces 14 118 13 [1,6,12,11,9,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122532 : Forces 14 118 13 [1,6,0,11,9,12,4,10,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122533 : Forces 14 118 13 [1,6,0,11,9,0,4,10,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122534 : Forces 14 118 13 [1,6,0,11,9,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step75026 : Forces 14 118 12 [1,6,0,11,9,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122531⟩, True.intro⟩, True.intro⟩, step122532⟩, True.intro⟩, True.intro⟩, step122533⟩, True.intro⟩, step122534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122535 : Forces 14 118 13 [1,6,0,0,9,11,4,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step155463 : Forces 14 118 14 [1,6,12,0,9,11,4,10,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155464 : Forces 14 118 14 [1,6,12,13,9,11,4,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step184209 : Forces 14 118 17 [1,6,12,0,9,11,4,10,13,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184210 : Forces 14 118 17 [1,6,12,16,9,11,4,10,13,8,0,3,2] [] Required := by
  refine collision 0 4 6 10 35 ?_
  decide +kernel

theorem step184211 : Forces 14 118 17 [1,6,12,0,9,11,4,10,13,8,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179491 : Forces 14 118 16 [1,6,12,0,9,11,4,10,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step184209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171111 : Forces 14 118 15 [1,6,12,0,9,11,4,10,13,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179491
  decide +kernel

theorem step155465 : Forces 14 118 14 [1,6,12,0,9,11,4,10,13,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step171111
  decide +kernel

theorem step155466 : Forces 14 118 14 [1,6,12,0,9,11,4,10,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step122536 : Forces 14 118 13 [1,6,12,0,9,11,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step155463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155465⟩, True.intro⟩, step155466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122537 : Forces 14 118 13 [1,6,0,12,9,11,4,10,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122538 : Forces 14 118 13 [1,6,0,0,9,11,4,10,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122539 : Forces 14 118 13 [1,6,0,0,9,11,4,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75027 : Forces 14 118 12 [1,6,0,0,9,11,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122536⟩, step122537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122538⟩, True.intro⟩, step122539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122540 : Forces 14 118 13 [1,6,0,0,9,0,4,10,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122541 : Forces 14 118 13 [1,6,12,0,9,0,4,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122542 : Forces 14 118 13 [1,6,0,12,9,0,4,10,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step122543 : Forces 14 118 13 [1,6,0,0,9,12,4,10,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step122544 : Forces 14 118 13 [1,6,0,0,9,0,4,10,11,8,12,3,2] [] Required := by
  refine collision 6 9 9 13 25 ?_
  decide +kernel

theorem step75028 : Forces 14 118 12 [1,6,0,0,9,0,4,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122541⟩, step122542⟩, True.intro⟩, step122543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75029 : Forces 14 118 12 [1,6,0,0,9,0,4,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39286 : Forces 14 118 11 [1,6,0,0,9,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75025⟩, step75026⟩, True.intro⟩, step75027⟩, True.intro⟩, True.intro⟩, step75028⟩, True.intro⟩, step75029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75030 : Forces 14 118 12 [1,6,0,0,9,0,4,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75031 : Forces 14 118 12 [1,6,11,0,9,0,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step75032 : Forces 14 118 12 [1,6,0,11,9,0,4,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step122545 : Forces 14 118 13 [1,6,0,0,9,11,4,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122546 : Forces 14 118 13 [1,6,12,0,9,11,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step122547 : Forces 14 118 13 [1,6,0,12,9,11,4,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122548 : Forces 14 118 13 [1,6,0,0,9,11,4,12,10,8,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1b356a1ab48f2c518828c2),(455,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step122549 : Forces 14 118 13 [1,6,0,0,9,11,4,0,10,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75033 : Forces 14 118 12 [1,6,0,0,9,11,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step122545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122546⟩, step122547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122548⟩, True.intro⟩, True.intro⟩, step122549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75034 : Forces 14 118 12 [1,6,0,0,9,0,4,11,10,8,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75035 : Forces 14 118 12 [1,6,0,0,9,0,4,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39287 : Forces 14 118 11 [1,6,0,0,9,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step75030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75031⟩, step75032⟩, True.intro⟩, step75033⟩, True.intro⟩, step75034⟩, True.intro⟩, True.intro⟩, step75035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39288 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,8,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21071 : Forces 14 118 10 [1,6,0,0,9,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39283⟩, step39284⟩, True.intro⟩, step39285⟩, True.intro⟩, step39286⟩, step39287⟩, True.intro⟩, step39288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39289 : Forces 14 118 11 [1,6,0,0,0,9,4,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step75036 : Forces 14 118 12 [1,6,10,0,0,9,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step122550 : Forces 14 118 13 [1,6,10,11,0,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step122551 : Forces 14 118 13 [1,6,10,11,12,9,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122552 : Forces 14 118 13 [1,6,10,11,0,9,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step171112 : Forces 14 118 15 [1,6,10,11,0,9,4,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171113 : Forces 14 118 15 [1,6,10,11,14,9,4,0,12,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step171114 : Forces 14 118 15 [1,6,10,11,0,9,4,14,12,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step171115 : Forces 14 118 15 [1,6,10,11,0,9,4,0,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155467 : Forces 14 118 14 [1,6,10,11,0,9,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step171112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171113⟩, True.intro⟩, True.intro⟩, step171114⟩, True.intro⟩, True.intro⟩, step171115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122553 : Forces 14 118 13 [1,6,10,11,0,9,4,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155467
  decide +kernel

theorem step122554 : Forces 14 118 13 [1,6,10,11,0,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75037 : Forces 14 118 12 [1,6,10,11,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122551⟩, True.intro⟩, True.intro⟩, step122552⟩, step122553⟩, True.intro⟩, step122554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122555 : Forces 14 118 13 [1,6,10,0,11,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122556 : Forces 14 118 13 [1,6,10,12,11,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x1b356a36a94838a418420a),(333,p 0xd9ab51554941c420c),(333,p 0xd9ab5154c841c420c)] ?_
  decide +kernel

theorem step122557 : Forces 14 118 13 [1,6,10,0,11,9,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122558 : Forces 14 118 13 [1,6,10,0,11,9,4,0,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122559 : Forces 14 118 13 [1,6,10,0,11,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75038 : Forces 14 118 12 [1,6,10,0,11,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122557⟩, step122558⟩, True.intro⟩, step122559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122560 : Forces 14 118 13 [1,6,10,0,0,9,4,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step122561 : Forces 14 118 13 [1,6,10,12,0,9,4,11,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step171116 : Forces 14 118 15 [1,6,10,0,12,9,4,11,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171117 : Forces 14 118 15 [1,6,10,14,12,9,4,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171118 : Forces 14 118 15 [1,6,10,0,12,9,4,11,14,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step171119 : Forces 14 118 15 [1,6,10,0,12,9,4,11,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155468 : Forces 14 118 14 [1,6,10,0,12,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171118⟩, True.intro⟩, step171119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122562 : Forces 14 118 13 [1,6,10,0,12,9,4,11,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155468
  decide +kernel

theorem step122563 : Forces 14 118 13 [1,6,10,0,0,9,4,11,12,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2258841842082102),(1666,p 0x162108)] ?_
  decide +kernel

theorem step122564 : Forces 14 118 13 [1,6,10,0,0,9,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75039 : Forces 14 118 12 [1,6,10,0,0,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122561⟩, step122562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122563⟩, True.intro⟩, step122564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122565 : Forces 14 118 13 [1,6,10,0,0,9,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171120 : Forces 14 118 15 [1,6,10,12,0,9,4,0,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171121 : Forces 14 118 15 [1,6,10,12,14,9,4,0,11,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171122 : Forces 14 118 15 [1,6,10,12,0,9,4,14,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step171123 : Forces 14 118 15 [1,6,10,12,0,9,4,0,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155469 : Forces 14 118 14 [1,6,10,12,0,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step171120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171121⟩, True.intro⟩, True.intro⟩, step171122⟩, True.intro⟩, True.intro⟩, step171123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122566 : Forces 14 118 13 [1,6,10,12,0,9,4,0,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155469
  decide +kernel

theorem step171124 : Forces 14 118 15 [1,6,10,0,12,9,4,0,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171125 : Forces 14 118 15 [1,6,10,14,12,9,4,0,11,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171126 : Forces 14 118 15 [1,6,10,0,12,9,4,14,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step171127 : Forces 14 118 15 [1,6,10,0,12,9,4,0,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155470 : Forces 14 118 14 [1,6,10,0,12,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step171124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171126⟩, True.intro⟩, True.intro⟩, step171127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122567 : Forces 14 118 13 [1,6,10,0,12,9,4,0,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155470
  decide +kernel

theorem step122568 : Forces 14 118 13 [1,6,10,0,0,9,4,12,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122569 : Forces 14 118 13 [1,6,10,0,0,9,4,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75040 : Forces 14 118 12 [1,6,10,0,0,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122566⟩, step122567⟩, True.intro⟩, True.intro⟩, step122568⟩, True.intro⟩, True.intro⟩, step122569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75041 : Forces 14 118 12 [1,6,10,0,0,9,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39290 : Forces 14 118 11 [1,6,10,0,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75037⟩, step75038⟩, True.intro⟩, True.intro⟩, step75039⟩, step75040⟩, True.intro⟩, step75041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75042 : Forces 14 118 12 [1,6,0,10,0,9,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122570 : Forces 14 118 13 [1,6,11,10,0,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step122571 : Forces 14 118 13 [1,6,11,10,12,9,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122572 : Forces 14 118 13 [1,6,11,10,0,9,4,12,0,8,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8a94940a49c4a4c4472902946),(1111,p 0x1b356a2a525025271e3148),(555,p 0x4a52)] ?_
  decide +kernel

theorem step171128 : Forces 14 118 15 [1,6,11,10,0,9,4,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171129 : Forces 14 118 15 [1,6,11,10,14,9,4,0,12,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step171130 : Forces 14 118 15 [1,6,11,10,0,9,4,14,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171131 : Forces 14 118 15 [1,6,11,10,0,9,4,0,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155471 : Forces 14 118 14 [1,6,11,10,0,9,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step171128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171129⟩, True.intro⟩, True.intro⟩, step171130⟩, True.intro⟩, True.intro⟩, step171131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122573 : Forces 14 118 13 [1,6,11,10,0,9,4,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155471
  decide +kernel

theorem step122574 : Forces 14 118 13 [1,6,11,10,0,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75043 : Forces 14 118 12 [1,6,11,10,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122571⟩, True.intro⟩, True.intro⟩, step122572⟩, step122573⟩, True.intro⟩, step122574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75044 : Forces 14 118 12 [1,6,0,10,11,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75045 : Forces 14 118 12 [1,6,0,10,0,9,4,11,0,8,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step122575 : Forces 14 118 13 [1,6,0,10,0,9,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122576 : Forces 14 118 13 [1,6,12,10,0,9,4,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122577 : Forces 14 118 13 [1,6,0,10,12,9,4,0,11,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122578 : Forces 14 118 13 [1,6,0,10,0,9,4,12,11,8,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122579 : Forces 14 118 13 [1,6,0,10,0,9,4,0,11,8,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step75046 : Forces 14 118 12 [1,6,0,10,0,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122576⟩, True.intro⟩, step122577⟩, True.intro⟩, True.intro⟩, step122578⟩, True.intro⟩, True.intro⟩, step122579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75047 : Forces 14 118 12 [1,6,0,10,0,9,4,0,0,8,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e25062239482c418820c2),(140,p 0xdaa4a0e21061e394824418820c2),(282,p 0xbaa4a0e21061e314824418820c2),(282,p 0xaaa4a0e21061e314824418820c2),(141,p 0xaa64a0e21061e314824418820c2),(281,p 0xaa6420e21061e314824318818c2),(282,p 0x1544841c394a1c318818c2)] ?_
  decide +kernel

theorem step39291 : Forces 14 118 11 [1,6,0,10,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75043⟩, True.intro⟩, step75044⟩, True.intro⟩, True.intro⟩, step75045⟩, step75046⟩, True.intro⟩, step75047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75048 : Forces 14 118 12 [1,6,0,0,10,9,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step122580 : Forces 14 118 13 [1,6,11,0,10,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122581 : Forces 14 118 13 [1,6,11,12,10,9,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step171132 : Forces 14 118 15 [1,6,11,0,10,9,4,12,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171133 : Forces 14 118 15 [1,6,11,14,10,9,4,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step179492 : Forces 14 118 16 [1,6,11,0,10,9,4,12,14,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179493 : Forces 14 118 16 [1,6,11,15,10,9,4,12,14,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step179494 : Forces 14 118 16 [1,6,11,0,10,9,4,12,14,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step171134 : Forces 14 118 15 [1,6,11,0,10,9,4,12,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step179492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171135 : Forces 14 118 15 [1,6,11,0,10,9,4,12,0,8,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step155472 : Forces 14 118 14 [1,6,11,0,10,9,4,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171134⟩, True.intro⟩, step171135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122582 : Forces 14 118 13 [1,6,11,0,10,9,4,12,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155472
  decide +kernel

theorem step171136 : Forces 14 118 15 [1,6,11,0,10,9,4,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171137 : Forces 14 118 15 [1,6,11,14,10,9,4,0,12,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171138 : Forces 14 118 15 [1,6,11,0,10,9,4,14,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171139 : Forces 14 118 15 [1,6,11,0,10,9,4,0,12,8,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step155473 : Forces 14 118 14 [1,6,11,0,10,9,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step171136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171138⟩, True.intro⟩, True.intro⟩, step171139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122583 : Forces 14 118 13 [1,6,11,0,10,9,4,0,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155473
  decide +kernel

theorem step122584 : Forces 14 118 13 [1,6,11,0,10,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75049 : Forces 14 118 12 [1,6,11,0,10,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122582⟩, step122583⟩, True.intro⟩, step122584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75050 : Forces 14 118 12 [1,6,0,11,10,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step122585 : Forces 14 118 13 [1,6,0,0,10,9,4,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step122586 : Forces 14 118 13 [1,6,12,0,10,9,4,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step122587 : Forces 14 118 13 [1,6,0,12,10,9,4,11,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122588 : Forces 14 118 13 [1,6,0,0,10,9,4,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step122589 : Forces 14 118 13 [1,6,0,0,10,9,4,11,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75051 : Forces 14 118 12 [1,6,0,0,10,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122586⟩, step122587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122588⟩, True.intro⟩, step122589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75052 : Forces 14 118 12 [1,6,0,0,10,9,4,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step75053 : Forces 14 118 12 [1,6,0,0,10,9,4,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step39292 : Forces 14 118 11 [1,6,0,0,10,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75049⟩, step75050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75051⟩, step75052⟩, True.intro⟩, step75053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75054 : Forces 14 118 12 [1,6,0,0,0,9,4,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step75055 : Forces 14 118 12 [1,6,11,0,0,9,4,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025272258841842082102)] ?_
  decide +kernel

theorem step75056 : Forces 14 118 12 [1,6,0,11,0,9,4,10,0,8,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step75057 : Forces 14 118 12 [1,6,0,0,11,9,4,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0x1b356a2a5250292712930d24418820c2),(556,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75058 : Forces 14 118 12 [1,6,0,0,0,9,4,10,11,8,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step75059 : Forces 14 118 12 [1,6,0,0,0,9,4,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39293 : Forces 14 118 11 [1,6,0,0,0,9,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75055⟩, step75056⟩, step75057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75058⟩, True.intro⟩, step75059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75060 : Forces 14 118 12 [1,6,0,0,0,9,4,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step75061 : Forces 14 118 12 [1,6,11,0,0,9,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step75062 : Forces 14 118 12 [1,6,0,11,0,9,4,0,10,8,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e290622394834518828c2),(555,p 0x366ad435692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step122590 : Forces 14 118 13 [1,6,0,0,11,9,4,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122591 : Forces 14 118 13 [1,6,12,0,11,9,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step122592 : Forces 14 118 13 [1,6,0,12,11,9,4,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122593 : Forces 14 118 13 [1,6,0,0,11,9,4,12,10,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step122594 : Forces 14 118 13 [1,6,0,0,11,9,4,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step75063 : Forces 14 118 12 [1,6,0,0,11,9,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step122590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122591⟩, step122592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122593⟩, True.intro⟩, True.intro⟩, step122594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75064 : Forces 14 118 12 [1,6,0,0,0,9,4,11,10,8,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step75065 : Forces 14 118 12 [1,6,0,0,0,9,4,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step39294 : Forces 14 118 11 [1,6,0,0,0,9,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step75060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75061⟩, step75062⟩, step75063⟩, True.intro⟩, True.intro⟩, step75064⟩, True.intro⟩, True.intro⟩, step75065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39295 : Forces 14 118 11 [1,6,0,0,0,9,4,0,0,8,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21072 : Forces 14 118 10 [1,6,0,0,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39290⟩, step39291⟩, step39292⟩, True.intro⟩, True.intro⟩, step39293⟩, step39294⟩, True.intro⟩, step39295⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
