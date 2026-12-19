import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28956 : Forces 14 118 11 [1,3,0,0,9,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53487 : Forces 14 118 12 [1,3,10,0,9,0,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step53488 : Forces 14 118 12 [1,3,10,11,9,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step92955 : Forces 14 118 13 [1,3,10,0,9,11,5,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step92956 : Forces 14 118 13 [1,3,10,12,9,11,5,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step92957 : Forces 14 118 13 [1,3,10,0,9,11,5,12,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174472 : Forces 14 118 16 [1,3,10,0,9,11,5,0,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174473 : Forces 14 118 16 [1,3,10,15,9,11,5,0,12,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step174474 : Forces 14 118 16 [1,3,10,0,9,11,5,15,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step185105 : Forces 14 118 18 [1,3,10,0,9,11,5,0,12,7,15,6,2] [17] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step185106 : Forces 14 118 18 [1,3,10,17,9,11,5,0,12,7,15,6,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step185107 : Forces 14 118 18 [1,3,10,0,9,11,5,17,12,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step181204 : Forces 14 118 17 [1,3,10,0,9,11,5,0,12,7,15,6,2] [] Required := by
  refine splitGap ?_ step185105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174475 : Forces 14 118 16 [1,3,10,0,9,11,5,0,12,7,15,6,2] [] Required := by
  refine advance 5 7 ?_ step181204
  decide +kernel

theorem step162584 : Forces 14 118 15 [1,3,10,0,9,11,5,0,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174474⟩, True.intro⟩, True.intro⟩, step174475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136147 : Forces 14 118 14 [1,3,10,0,9,11,5,0,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162584
  decide +kernel

theorem step92958 : Forces 14 118 13 [1,3,10,0,9,11,5,0,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136147
  decide +kernel

theorem step92959 : Forces 14 118 13 [1,3,10,0,9,11,5,0,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53489 : Forces 14 118 12 [1,3,10,0,9,11,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92957⟩, step92958⟩, True.intro⟩, step92959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92960 : Forces 14 118 13 [1,3,10,0,9,0,5,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step92961 : Forces 14 118 13 [1,3,10,12,9,0,5,11,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step92962 : Forces 14 118 13 [1,3,10,0,9,12,5,11,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174476 : Forces 14 118 16 [1,3,10,0,9,0,5,11,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174477 : Forces 14 118 16 [1,3,10,15,9,0,5,11,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185108 : Forces 14 118 18 [1,3,10,0,9,15,5,11,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185109 : Forces 14 118 18 [1,3,10,17,9,15,5,11,12,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step185110 : Forces 14 118 18 [1,3,10,0,9,15,5,11,12,7,17,6,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step181205 : Forces 14 118 17 [1,3,10,0,9,15,5,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step185108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174478 : Forces 14 118 16 [1,3,10,0,9,15,5,11,12,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181205
  decide +kernel

theorem step174479 : Forces 14 118 16 [1,3,10,0,9,0,5,11,12,7,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step162585 : Forces 14 118 15 [1,3,10,0,9,0,5,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174477⟩, True.intro⟩, step174478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136148 : Forces 14 118 14 [1,3,10,0,9,0,5,11,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162585
  decide +kernel

theorem step92963 : Forces 14 118 13 [1,3,10,0,9,0,5,11,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136148
  decide +kernel

theorem step92964 : Forces 14 118 13 [1,3,10,0,9,0,5,11,0,7,12,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x5ca4a04a4e44731458841842082102),(667,p 0x2a4a5044731458841842082102)] ?_
  decide +kernel

theorem step53490 : Forces 14 118 12 [1,3,10,0,9,0,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92961⟩, True.intro⟩, step92962⟩, True.intro⟩, True.intro⟩, step92963⟩, True.intro⟩, step92964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92965 : Forces 14 118 13 [1,3,10,0,9,0,5,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92966 : Forces 14 118 13 [1,3,10,12,9,0,5,0,11,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step174480 : Forces 14 118 16 [1,3,10,0,9,12,5,0,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174481 : Forces 14 118 16 [1,3,10,15,9,12,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step174482 : Forces 14 118 16 [1,3,10,0,9,12,5,15,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step174483 : Forces 14 118 16 [1,3,10,0,9,12,5,0,11,7,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step162586 : Forces 14 118 15 [1,3,10,0,9,12,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174482⟩, True.intro⟩, True.intro⟩, step174483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136149 : Forces 14 118 14 [1,3,10,0,9,12,5,0,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162586
  decide +kernel

theorem step92967 : Forces 14 118 13 [1,3,10,0,9,12,5,0,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136149
  decide +kernel

theorem step174484 : Forces 14 118 16 [1,3,10,0,9,0,5,12,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174485 : Forces 14 118 16 [1,3,10,15,9,0,5,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step181206 : Forces 14 118 17 [1,3,10,0,9,15,5,12,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181207 : Forces 14 118 17 [1,3,10,16,9,15,5,12,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step181208 : Forces 14 118 17 [1,3,10,0,9,15,5,12,11,7,16,6,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step174486 : Forces 14 118 16 [1,3,10,0,9,15,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174487 : Forces 14 118 16 [1,3,10,0,9,0,5,12,11,7,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step162587 : Forces 14 118 15 [1,3,10,0,9,0,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174485⟩, True.intro⟩, step174486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136150 : Forces 14 118 14 [1,3,10,0,9,0,5,12,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162587
  decide +kernel

theorem step92968 : Forces 14 118 13 [1,3,10,0,9,0,5,12,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136150
  decide +kernel

theorem step92969 : Forces 14 118 13 [1,3,10,0,9,0,5,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53491 : Forces 14 118 12 [1,3,10,0,9,0,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step92965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92966⟩, True.intro⟩, step92967⟩, True.intro⟩, step92968⟩, True.intro⟩, True.intro⟩, step92969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53492 : Forces 14 118 12 [1,3,10,0,9,0,5,0,0,7,11,6,2] [] Required := by
  refine priced 9998 [(588,p 0xdaa520e44831468a41852082902),(588,p 0xaa6420e3c731458841842082102),(1177,p 0x2a89083873182108),(588,p 0x2689083873182108)] ?_
  decide +kernel

theorem step28957 : Forces 14 118 11 [1,3,10,0,9,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53488⟩, True.intro⟩, step53489⟩, True.intro⟩, step53490⟩, step53491⟩, True.intro⟩, step53492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28958 : Forces 14 118 11 [1,3,0,10,9,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step53493 : Forces 14 118 12 [1,3,0,0,9,10,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53494 : Forces 14 118 12 [1,3,11,0,9,10,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53495 : Forces 14 118 12 [1,3,0,11,9,10,5,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92970 : Forces 14 118 13 [1,3,0,0,9,10,5,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92971 : Forces 14 118 13 [1,3,12,0,9,10,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92972 : Forces 14 118 13 [1,3,0,12,9,10,5,11,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92973 : Forces 14 118 13 [1,3,0,0,9,10,5,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step92974 : Forces 14 118 13 [1,3,0,0,9,10,5,11,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step53496 : Forces 14 118 12 [1,3,0,0,9,10,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92971⟩, step92972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92973⟩, True.intro⟩, step92974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92975 : Forces 14 118 13 [1,3,0,0,9,10,5,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92976 : Forces 14 118 13 [1,3,12,0,9,10,5,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92977 : Forces 14 118 13 [1,3,0,12,9,10,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92978 : Forces 14 118 13 [1,3,0,0,9,10,5,12,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step92979 : Forces 14 118 13 [1,3,0,0,9,10,5,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53497 : Forces 14 118 12 [1,3,0,0,9,10,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step92975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92976⟩, step92977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92978⟩, True.intro⟩, True.intro⟩, step92979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53498 : Forces 14 118 12 [1,3,0,0,9,10,5,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step28959 : Forces 14 118 11 [1,3,0,0,9,10,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53494⟩, step53495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53496⟩, step53497⟩, True.intro⟩, step53498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53499 : Forces 14 118 12 [1,3,0,0,9,0,5,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53500 : Forces 14 118 12 [1,3,11,0,9,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92980 : Forces 14 118 13 [1,3,0,11,9,0,5,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step92981 : Forces 14 118 13 [1,3,12,11,9,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92982 : Forces 14 118 13 [1,3,0,11,9,12,5,10,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92983 : Forces 14 118 13 [1,3,0,11,9,0,5,10,12,7,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab48c5a05ace4c831439882c518828c2),(833,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step92984 : Forces 14 118 13 [1,3,0,11,9,0,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53501 : Forces 14 118 12 [1,3,0,11,9,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92981⟩, True.intro⟩, True.intro⟩, step92982⟩, True.intro⟩, True.intro⟩, step92983⟩, True.intro⟩, step92984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92985 : Forces 14 118 13 [1,3,0,0,9,11,5,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92986 : Forces 14 118 13 [1,3,12,0,9,11,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92987 : Forces 14 118 13 [1,3,0,12,9,11,5,10,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92988 : Forces 14 118 13 [1,3,0,0,9,11,5,10,12,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step92989 : Forces 14 118 13 [1,3,0,0,9,11,5,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53502 : Forces 14 118 12 [1,3,0,0,9,11,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92986⟩, step92987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92988⟩, True.intro⟩, step92989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92990 : Forces 14 118 13 [1,3,0,0,9,0,5,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step92991 : Forces 14 118 13 [1,3,12,0,9,0,5,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92992 : Forces 14 118 13 [1,3,0,12,9,0,5,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step92993 : Forces 14 118 13 [1,3,0,0,9,12,5,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step92994 : Forces 14 118 13 [1,3,0,0,9,0,5,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53503 : Forces 14 118 12 [1,3,0,0,9,0,5,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step92990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92991⟩, step92992⟩, True.intro⟩, step92993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92995 : Forces 14 118 13 [1,3,0,0,9,0,5,10,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step92996 : Forces 14 118 13 [1,3,12,0,9,0,5,10,0,7,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136151 : Forces 14 118 14 [1,3,0,12,9,0,5,10,0,7,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136152 : Forces 14 118 14 [1,3,13,12,9,0,5,10,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136153 : Forces 14 118 14 [1,3,0,12,9,13,5,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step136154 : Forces 14 118 14 [1,3,0,12,9,0,5,10,13,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step92997 : Forces 14 118 13 [1,3,0,12,9,0,5,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step136151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136152⟩, True.intro⟩, True.intro⟩, step136153⟩, True.intro⟩, True.intro⟩, step136154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92998 : Forces 14 118 13 [1,3,0,0,9,12,5,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92999 : Forces 14 118 13 [1,3,0,0,9,0,5,10,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53504 : Forces 14 118 12 [1,3,0,0,9,0,5,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step92995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92996⟩, step92997⟩, True.intro⟩, step92998⟩, True.intro⟩, True.intro⟩, step92999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28960 : Forces 14 118 11 [1,3,0,0,9,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53500⟩, step53501⟩, True.intro⟩, step53502⟩, True.intro⟩, True.intro⟩, step53503⟩, True.intro⟩, step53504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53505 : Forces 14 118 12 [1,3,0,0,9,0,5,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step93000 : Forces 14 118 13 [1,3,11,0,9,0,5,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step93001 : Forces 14 118 13 [1,3,11,12,9,0,5,0,10,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step93002 : Forces 14 118 13 [1,3,11,0,9,12,5,0,10,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step93003 : Forces 14 118 13 [1,3,11,0,9,0,5,12,10,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step93004 : Forces 14 118 13 [1,3,11,0,9,0,5,0,10,7,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53506 : Forces 14 118 12 [1,3,11,0,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step93000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93001⟩, True.intro⟩, step93002⟩, True.intro⟩, step93003⟩, True.intro⟩, True.intro⟩, step93004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53507 : Forces 14 118 12 [1,3,0,11,9,0,5,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step93005 : Forces 14 118 13 [1,3,0,0,9,11,5,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step93006 : Forces 14 118 13 [1,3,12,0,9,11,5,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step93007 : Forces 14 118 13 [1,3,0,12,9,11,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93008 : Forces 14 118 13 [1,3,0,0,9,11,5,12,10,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step93009 : Forces 14 118 13 [1,3,0,0,9,11,5,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53508 : Forces 14 118 12 [1,3,0,0,9,11,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step93005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93006⟩, step93007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93008⟩, True.intro⟩, True.intro⟩, step93009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53509 : Forces 14 118 12 [1,3,0,0,9,0,5,11,10,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step53510 : Forces 14 118 12 [1,3,0,0,9,0,5,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28961 : Forces 14 118 11 [1,3,0,0,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step53505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53506⟩, step53507⟩, True.intro⟩, step53508⟩, True.intro⟩, step53509⟩, True.intro⟩, True.intro⟩, step53510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28962 : Forces 14 118 11 [1,3,0,0,9,0,5,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15397 : Forces 14 118 10 [1,3,0,0,9,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28957⟩, step28958⟩, True.intro⟩, step28959⟩, True.intro⟩, step28960⟩, step28961⟩, True.intro⟩, step28962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28963 : Forces 14 118 11 [1,3,0,0,0,9,5,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28964 : Forces 14 118 11 [1,3,10,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step53511 : Forces 14 118 12 [1,3,0,10,0,9,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53512 : Forces 14 118 12 [1,3,11,10,0,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step93010 : Forces 14 118 13 [1,3,0,10,11,9,5,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step93011 : Forces 14 118 13 [1,3,12,10,11,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step93012 : Forces 14 118 13 [1,3,0,10,11,9,5,12,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93013 : Forces 14 118 13 [1,3,0,10,11,9,5,0,12,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93014 : Forces 14 118 13 [1,3,0,10,11,9,5,0,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53513 : Forces 14 118 12 [1,3,0,10,11,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93012⟩, step93013⟩, True.intro⟩, step93014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93015 : Forces 14 118 13 [1,3,0,10,0,9,5,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93016 : Forces 14 118 13 [1,3,12,10,0,9,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93017 : Forces 14 118 13 [1,3,0,10,12,9,5,11,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93018 : Forces 14 118 13 [1,3,0,10,0,9,5,11,12,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step93019 : Forces 14 118 13 [1,3,0,10,0,9,5,11,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step53514 : Forces 14 118 12 [1,3,0,10,0,9,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93016⟩, True.intro⟩, step93017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93018⟩, True.intro⟩, step93019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93020 : Forces 14 118 13 [1,3,0,10,0,9,5,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step136155 : Forces 14 118 14 [1,3,12,10,0,9,5,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step136156 : Forces 14 118 14 [1,3,12,10,13,9,5,0,11,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step136157 : Forces 14 118 14 [1,3,12,10,0,9,5,13,11,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step136158 : Forces 14 118 14 [1,3,12,10,0,9,5,0,11,7,13,6,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step93021 : Forces 14 118 13 [1,3,12,10,0,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step136155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136156⟩, True.intro⟩, True.intro⟩, step136157⟩, True.intro⟩, True.intro⟩, step136158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93022 : Forces 14 118 13 [1,3,0,10,12,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93023 : Forces 14 118 13 [1,3,0,10,0,9,5,12,11,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step93024 : Forces 14 118 13 [1,3,0,10,0,9,5,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53515 : Forces 14 118 12 [1,3,0,10,0,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step93020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93021⟩, True.intro⟩, step93022⟩, True.intro⟩, True.intro⟩, step93023⟩, True.intro⟩, True.intro⟩, step93024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53516 : Forces 14 118 12 [1,3,0,10,0,9,5,0,0,7,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28965 : Forces 14 118 11 [1,3,0,10,0,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53512⟩, True.intro⟩, step53513⟩, True.intro⟩, True.intro⟩, step53514⟩, step53515⟩, True.intro⟩, step53516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53517 : Forces 14 118 12 [1,3,0,0,10,9,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53518 : Forces 14 118 12 [1,3,11,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step93025 : Forces 14 118 13 [1,3,0,11,10,9,5,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step93026 : Forces 14 118 13 [1,3,12,11,10,9,5,0,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step93027 : Forces 14 118 13 [1,3,0,11,10,9,5,12,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93028 : Forces 14 118 13 [1,3,0,11,10,9,5,0,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step93029 : Forces 14 118 13 [1,3,0,11,10,9,5,0,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step53519 : Forces 14 118 12 [1,3,0,11,10,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93027⟩, step93028⟩, True.intro⟩, step93029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93030 : Forces 14 118 13 [1,3,0,0,10,9,5,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93031 : Forces 14 118 13 [1,3,12,0,10,9,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93032 : Forces 14 118 13 [1,3,0,12,10,9,5,11,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93033 : Forces 14 118 13 [1,3,0,0,10,9,5,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step93034 : Forces 14 118 13 [1,3,0,0,10,9,5,11,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step53520 : Forces 14 118 12 [1,3,0,0,10,9,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93031⟩, step93032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93033⟩, True.intro⟩, step93034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93035 : Forces 14 118 13 [1,3,0,0,10,9,5,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step136159 : Forces 14 118 14 [1,3,12,0,10,9,5,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136160 : Forces 14 118 14 [1,3,12,13,10,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 10003 [(732,p 0xd9ab50d5a4b94838a4184a0a),(488,p 0x6cb5a84210),(731,p 0xb5ac4210)] ?_
  decide +kernel

theorem step136161 : Forces 14 118 14 [1,3,12,0,10,9,5,13,11,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step136162 : Forces 14 118 14 [1,3,12,0,10,9,5,0,11,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step93036 : Forces 14 118 13 [1,3,12,0,10,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step136159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136161⟩, True.intro⟩, True.intro⟩, step136162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93037 : Forces 14 118 13 [1,3,0,12,10,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93038 : Forces 14 118 13 [1,3,0,0,10,9,5,12,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step93039 : Forces 14 118 13 [1,3,0,0,10,9,5,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53521 : Forces 14 118 12 [1,3,0,0,10,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step93035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93036⟩, step93037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93038⟩, True.intro⟩, True.intro⟩, step93039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53522 : Forces 14 118 12 [1,3,0,0,10,9,5,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step28966 : Forces 14 118 11 [1,3,0,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53518⟩, step53519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53520⟩, step53521⟩, True.intro⟩, step53522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53523 : Forces 14 118 12 [1,3,0,0,0,9,5,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step53524 : Forces 14 118 12 [1,3,11,0,0,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53525 : Forces 14 118 12 [1,3,0,11,0,9,5,10,0,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93040 : Forces 14 118 13 [1,3,0,0,11,9,5,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93041 : Forces 14 118 13 [1,3,12,0,11,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93042 : Forces 14 118 13 [1,3,0,12,11,9,5,10,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93043 : Forces 14 118 13 [1,3,0,0,11,9,5,10,12,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step93044 : Forces 14 118 13 [1,3,0,0,11,9,5,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53526 : Forces 14 118 12 [1,3,0,0,11,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93041⟩, step93042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93043⟩, True.intro⟩, step93044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53527 : Forces 14 118 12 [1,3,0,0,0,9,5,10,11,7,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53528 : Forces 14 118 12 [1,3,0,0,0,9,5,10,0,7,11,6,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step28967 : Forces 14 118 11 [1,3,0,0,0,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53524⟩, step53525⟩, step53526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53527⟩, True.intro⟩, step53528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53529 : Forces 14 118 12 [1,3,0,0,0,9,5,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53530 : Forces 14 118 12 [1,3,11,0,0,9,5,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step93045 : Forces 14 118 13 [1,3,0,11,0,9,5,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step136163 : Forces 14 118 14 [1,3,12,11,0,9,5,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step136164 : Forces 14 118 14 [1,3,12,11,13,9,5,0,10,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step136165 : Forces 14 118 14 [1,3,12,11,0,9,5,13,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step136166 : Forces 14 118 14 [1,3,12,11,0,9,5,0,10,7,13,6,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step93046 : Forces 14 118 13 [1,3,12,11,0,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step136163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136164⟩, True.intro⟩, True.intro⟩, step136165⟩, True.intro⟩, True.intro⟩, step136166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93047 : Forces 14 118 13 [1,3,0,11,12,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93048 : Forces 14 118 13 [1,3,0,11,0,9,5,12,10,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step93049 : Forces 14 118 13 [1,3,0,11,0,9,5,0,10,7,12,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53531 : Forces 14 118 12 [1,3,0,11,0,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step93045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93046⟩, True.intro⟩, step93047⟩, True.intro⟩, True.intro⟩, step93048⟩, True.intro⟩, True.intro⟩, step93049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93050 : Forces 14 118 13 [1,3,0,0,11,9,5,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step136167 : Forces 14 118 14 [1,3,12,0,11,9,5,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136168 : Forces 14 118 14 [1,3,12,13,11,9,5,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step136169 : Forces 14 118 14 [1,3,12,0,11,9,5,13,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step136170 : Forces 14 118 14 [1,3,12,0,11,9,5,0,10,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step93051 : Forces 14 118 13 [1,3,12,0,11,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step136167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136169⟩, True.intro⟩, True.intro⟩, step136170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93052 : Forces 14 118 13 [1,3,0,12,11,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93053 : Forces 14 118 13 [1,3,0,0,11,9,5,12,10,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step93054 : Forces 14 118 13 [1,3,0,0,11,9,5,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53532 : Forces 14 118 12 [1,3,0,0,11,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step93050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93051⟩, step93052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93053⟩, True.intro⟩, True.intro⟩, step93054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53533 : Forces 14 118 12 [1,3,0,0,0,9,5,11,10,7,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53534 : Forces 14 118 12 [1,3,0,0,0,9,5,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28968 : Forces 14 118 11 [1,3,0,0,0,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step53529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53530⟩, step53531⟩, step53532⟩, True.intro⟩, True.intro⟩, step53533⟩, True.intro⟩, True.intro⟩, step53534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28969 : Forces 14 118 11 [1,3,0,0,0,9,5,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step15398 : Forces 14 118 10 [1,3,0,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28964⟩, step28965⟩, step28966⟩, True.intro⟩, True.intro⟩, step28967⟩, step28968⟩, True.intro⟩, step28969⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
