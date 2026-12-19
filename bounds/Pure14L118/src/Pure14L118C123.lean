import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13413 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,8,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step25605 : Forces 14 118 11 [1,6,9,0,0,0,4,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step25606 : Forces 14 118 11 [1,6,9,10,0,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step47449 : Forces 14 118 12 [1,6,9,0,10,0,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47450 : Forces 14 118 12 [1,6,9,11,10,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step47451 : Forces 14 118 12 [1,6,9,0,10,11,4,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step47452 : Forces 14 118 12 [1,6,9,0,10,0,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85848 : Forces 14 118 13 [1,6,9,0,10,0,4,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85849 : Forces 14 118 13 [1,6,9,12,10,0,4,0,11,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step85850 : Forces 14 118 13 [1,6,9,0,10,12,4,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85851 : Forces 14 118 13 [1,6,9,0,10,0,4,12,11,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85852 : Forces 14 118 13 [1,6,9,0,10,0,4,0,11,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step47453 : Forces 14 118 12 [1,6,9,0,10,0,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85849⟩, True.intro⟩, step85850⟩, True.intro⟩, step85851⟩, True.intro⟩, True.intro⟩, step85852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47454 : Forces 14 118 12 [1,6,9,0,10,0,4,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25607 : Forces 14 118 11 [1,6,9,0,10,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47450⟩, True.intro⟩, step47451⟩, True.intro⟩, step47452⟩, step47453⟩, True.intro⟩, step47454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47455 : Forces 14 118 12 [1,6,9,0,0,10,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47456 : Forces 14 118 12 [1,6,9,11,0,10,4,0,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51554941c420c3c62902946),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step85853 : Forces 14 118 13 [1,6,9,0,11,10,4,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85854 : Forces 14 118 13 [1,6,9,12,11,10,4,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step85855 : Forces 14 118 13 [1,6,9,0,11,10,4,12,0,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step132489 : Forces 14 118 14 [1,6,9,0,11,10,4,0,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132490 : Forces 14 118 14 [1,6,9,13,11,10,4,0,12,8,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0xd9ab50d5a4a948389418420a),(1053,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step132491 : Forces 14 118 14 [1,6,9,0,11,10,4,13,12,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step132492 : Forces 14 118 14 [1,6,9,0,11,10,4,0,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85856 : Forces 14 118 13 [1,6,9,0,11,10,4,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step132489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132491⟩, True.intro⟩, True.intro⟩, step132492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85857 : Forces 14 118 13 [1,6,9,0,11,10,4,0,0,8,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47457 : Forces 14 118 12 [1,6,9,0,11,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85855⟩, step85856⟩, True.intro⟩, step85857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47458 : Forces 14 118 12 [1,6,9,0,0,10,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85858 : Forces 14 118 13 [1,6,9,0,0,10,4,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85859 : Forces 14 118 13 [1,6,9,12,0,10,4,0,11,8,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step132493 : Forces 14 118 14 [1,6,9,0,12,10,4,0,11,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132494 : Forces 14 118 14 [1,6,9,13,12,10,4,0,11,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step186409 : Forces 14 118 19 [1,6,9,0,12,10,4,13,11,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186410 : Forces 14 118 19 [1,6,9,18,12,10,4,13,11,8,0,2,3] [] Required := by
  refine collision 0 5 5 10 46 ?_
  decide +kernel

theorem step186411 : Forces 14 118 19 [1,6,9,0,12,10,4,13,11,8,18,2,3] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step184882 : Forces 14 118 18 [1,6,9,0,12,10,4,13,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step186409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180654 : Forces 14 118 17 [1,6,9,0,12,10,4,13,11,8,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184882
  decide +kernel

theorem step173619 : Forces 14 118 16 [1,6,9,0,12,10,4,13,11,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180654
  decide +kernel

theorem step160511 : Forces 14 118 15 [1,6,9,0,12,10,4,13,11,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173619
  decide +kernel

theorem step132495 : Forces 14 118 14 [1,6,9,0,12,10,4,13,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step160511
  decide +kernel

theorem step132496 : Forces 14 118 14 [1,6,9,0,12,10,4,0,11,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85860 : Forces 14 118 13 [1,6,9,0,12,10,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step132493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132495⟩, True.intro⟩, True.intro⟩, step132496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85861 : Forces 14 118 13 [1,6,9,0,0,10,4,12,11,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85862 : Forces 14 118 13 [1,6,9,0,0,10,4,0,11,8,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47459 : Forces 14 118 12 [1,6,9,0,0,10,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85859⟩, step85860⟩, True.intro⟩, True.intro⟩, step85861⟩, True.intro⟩, True.intro⟩, step85862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47460 : Forces 14 118 12 [1,6,9,0,0,10,4,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25608 : Forces 14 118 11 [1,6,9,0,0,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47456⟩, step47457⟩, True.intro⟩, True.intro⟩, step47458⟩, step47459⟩, True.intro⟩, step47460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25609 : Forces 14 118 11 [1,6,9,0,0,0,4,10,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25610 : Forces 14 118 11 [1,6,9,0,0,0,4,0,10,8,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step25611 : Forces 14 118 11 [1,6,9,0,0,0,4,0,0,8,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13414 : Forces 14 118 10 [1,6,9,0,0,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25606⟩, step25607⟩, step25608⟩, True.intro⟩, step25609⟩, step25610⟩, True.intro⟩, step25611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13415 : Forces 14 118 10 [1,6,0,9,0,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step25612 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47461 : Forces 14 118 12 [1,6,10,0,9,0,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47462 : Forces 14 118 12 [1,6,10,11,9,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step85863 : Forces 14 118 13 [1,6,10,0,9,11,4,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85864 : Forces 14 118 13 [1,6,10,12,9,11,4,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step85865 : Forces 14 118 13 [1,6,10,0,9,11,4,12,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85866 : Forces 14 118 13 [1,6,10,0,9,11,4,0,12,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85867 : Forces 14 118 13 [1,6,10,0,9,11,4,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47463 : Forces 14 118 12 [1,6,10,0,9,11,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85865⟩, step85866⟩, True.intro⟩, step85867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85868 : Forces 14 118 13 [1,6,10,0,9,0,4,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85869 : Forces 14 118 13 [1,6,10,12,9,0,4,11,0,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step85870 : Forces 14 118 13 [1,6,10,0,9,12,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step132497 : Forces 14 118 14 [1,6,10,0,9,0,4,11,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132498 : Forces 14 118 14 [1,6,10,13,9,0,4,11,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step132499 : Forces 14 118 14 [1,6,10,0,9,13,4,11,12,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step132500 : Forces 14 118 14 [1,6,10,0,9,0,4,11,12,8,13,2,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step85871 : Forces 14 118 13 [1,6,10,0,9,0,4,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step132497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132498⟩, True.intro⟩, step132499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85872 : Forces 14 118 13 [1,6,10,0,9,0,4,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47464 : Forces 14 118 12 [1,6,10,0,9,0,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85869⟩, True.intro⟩, step85870⟩, True.intro⟩, True.intro⟩, step85871⟩, True.intro⟩, step85872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47465 : Forces 14 118 12 [1,6,10,0,9,0,4,0,11,8,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step47466 : Forces 14 118 12 [1,6,10,0,9,0,4,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25613 : Forces 14 118 11 [1,6,10,0,9,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47462⟩, True.intro⟩, step47463⟩, True.intro⟩, step47464⟩, step47465⟩, True.intro⟩, step47466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25614 : Forces 14 118 11 [1,6,0,10,9,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 9999 [(35,p 0x6cd5a8db66a0e54a314498844718838c2),(249,p 0x6cd5a8daa520e4c8314418834518828c2),(709,p 0x6cd5a8daa520e44831439882c518828c2),(142,p 0x6cd5a8aa6420e447314318824318818c2)] ?_
  decide +kernel

theorem step47467 : Forces 14 118 12 [1,6,0,0,9,10,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step85873 : Forces 14 118 13 [1,6,11,0,9,10,4,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85874 : Forces 14 118 13 [1,6,11,12,9,10,4,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step132501 : Forces 14 118 14 [1,6,11,0,9,10,4,12,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132502 : Forces 14 118 14 [1,6,11,13,9,10,4,12,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step173620 : Forces 14 118 16 [1,6,11,0,9,10,4,12,13,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173621 : Forces 14 118 16 [1,6,11,15,9,10,4,12,13,8,0,2,3] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step173622 : Forces 14 118 16 [1,6,11,0,9,10,4,12,13,8,15,2,3] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step160512 : Forces 14 118 15 [1,6,11,0,9,10,4,12,13,8,0,2,3] [] Required := by
  refine splitGap ?_ step173620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132503 : Forces 14 118 14 [1,6,11,0,9,10,4,12,13,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step160512
  decide +kernel

theorem step132504 : Forces 14 118 14 [1,6,11,0,9,10,4,12,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85875 : Forces 14 118 13 [1,6,11,0,9,10,4,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132503⟩, True.intro⟩, step132504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132505 : Forces 14 118 14 [1,6,11,0,9,10,4,0,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132506 : Forces 14 118 14 [1,6,11,13,9,10,4,0,12,8,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0xd9ab50d5a4a948389418420a),(1053,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step132507 : Forces 14 118 14 [1,6,11,0,9,10,4,13,12,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step132508 : Forces 14 118 14 [1,6,11,0,9,10,4,0,12,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85876 : Forces 14 118 13 [1,6,11,0,9,10,4,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step132505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132507⟩, True.intro⟩, True.intro⟩, step132508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85877 : Forces 14 118 13 [1,6,11,0,9,10,4,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47468 : Forces 14 118 12 [1,6,11,0,9,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85875⟩, step85876⟩, True.intro⟩, step85877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47469 : Forces 14 118 12 [1,6,0,11,9,10,4,0,0,8,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d52907128308414420834518828c2),(111,p 0x1b356a36a948389418420a2c418820c2),(333,p 0x1b356a329928388418420a2c418820c2),(56,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step47470 : Forces 14 118 12 [1,6,0,0,9,10,4,11,0,8,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a2e5250292712930f2c418820c2),(1,p 0xd9ab515292812938d24418820c2),(1,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step47471 : Forces 14 118 12 [1,6,0,0,9,10,4,0,11,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step47472 : Forces 14 118 12 [1,6,0,0,9,10,4,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step25615 : Forces 14 118 11 [1,6,0,0,9,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47468⟩, step47469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47470⟩, step47471⟩, True.intro⟩, step47472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47473 : Forces 14 118 12 [1,6,0,0,9,0,4,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step85878 : Forces 14 118 13 [1,6,11,0,9,0,4,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85879 : Forces 14 118 13 [1,6,11,12,9,0,4,10,0,8,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step132509 : Forces 14 118 14 [1,6,11,0,9,12,4,10,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132510 : Forces 14 118 14 [1,6,11,13,9,12,4,10,0,8,0,2,3] [] Required := by
  refine priced 9998 [(444,p 0x6cd5a8d96940a49c4a4c),(223,p 0x6cd5a8b94940a49c4a4c),(666,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step132511 : Forces 14 118 14 [1,6,11,0,9,12,4,10,13,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132512 : Forces 14 118 14 [1,6,11,0,9,12,4,10,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85880 : Forces 14 118 13 [1,6,11,0,9,12,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132511⟩, True.intro⟩, step132512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85881 : Forces 14 118 13 [1,6,11,0,9,0,4,10,12,8,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x6cd5a86ad24c831478a41852082902),(1,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step85882 : Forces 14 118 13 [1,6,11,0,9,0,4,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47474 : Forces 14 118 12 [1,6,11,0,9,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85879⟩, True.intro⟩, step85880⟩, True.intro⟩, True.intro⟩, step85881⟩, True.intro⟩, step85882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47475 : Forces 14 118 12 [1,6,0,11,9,0,4,10,0,8,0,2,3] [] Required := by
  refine priced 10002 [(638,p 0x366ad46ca4a0524e4c831439882c518828c2),(213,p 0x366ad464a4a0524e44831439882c518828c2),(213,p 0x366ad454a4a04a4e44831431882c418820c2),(213,p 0x1b356a2a4a50252722398a24318818c2)] ?_
  decide +kernel

theorem step47476 : Forces 14 118 12 [1,6,0,0,9,11,4,10,0,8,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a2e5250292712930f2c418820c2),(1,p 0xd9ab515292812938d24418820c2),(1,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step47477 : Forces 14 118 12 [1,6,0,0,9,0,4,10,11,8,0,2,3] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a4990628f2c518828c2),(1,p 0xd9ab50c5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step47478 : Forces 14 118 12 [1,6,0,0,9,0,4,10,0,8,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd94940a49c990628f2c518828c2),(357,p 0xa92940949c88e628b24418820c2),(358,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step25616 : Forces 14 118 11 [1,6,0,0,9,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47474⟩, step47475⟩, True.intro⟩, step47476⟩, True.intro⟩, True.intro⟩, step47477⟩, True.intro⟩, step47478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25617 : Forces 14 118 11 [1,6,0,0,9,0,4,0,10,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step25618 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,8,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13416 : Forces 14 118 10 [1,6,0,0,9,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25613⟩, step25614⟩, True.intro⟩, step25615⟩, True.intro⟩, step25616⟩, step25617⟩, True.intro⟩, step25618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25619 : Forces 14 118 11 [1,6,0,0,0,9,4,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step47479 : Forces 14 118 12 [1,6,10,0,0,9,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47480 : Forces 14 118 12 [1,6,10,11,0,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46d529071283111ca40c51852882942),(953,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step85883 : Forces 14 118 13 [1,6,10,0,11,9,4,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85884 : Forces 14 118 13 [1,6,10,12,11,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1b356a36b94838a4184a0a),(666,p 0xd98b51544841c420c)] ?_
  decide +kernel

theorem step85885 : Forces 14 118 13 [1,6,10,0,11,9,4,12,0,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85886 : Forces 14 118 13 [1,6,10,0,11,9,4,0,12,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85887 : Forces 14 118 13 [1,6,10,0,11,9,4,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47481 : Forces 14 118 12 [1,6,10,0,11,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85885⟩, step85886⟩, True.intro⟩, step85887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47482 : Forces 14 118 12 [1,6,10,0,0,9,4,11,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step85888 : Forces 14 118 13 [1,6,10,0,0,9,4,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85889 : Forces 14 118 13 [1,6,10,12,0,9,4,0,11,8,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step160513 : Forces 14 118 15 [1,6,10,0,12,9,4,0,11,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160514 : Forces 14 118 15 [1,6,10,14,12,9,4,0,11,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160515 : Forces 14 118 15 [1,6,10,0,12,9,4,14,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160516 : Forces 14 118 15 [1,6,10,0,12,9,4,0,11,8,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132513 : Forces 14 118 14 [1,6,10,0,12,9,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step160513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160515⟩, True.intro⟩, True.intro⟩, step160516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85890 : Forces 14 118 13 [1,6,10,0,12,9,4,0,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132513
  decide +kernel

theorem step85891 : Forces 14 118 13 [1,6,10,0,0,9,4,12,11,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85892 : Forces 14 118 13 [1,6,10,0,0,9,4,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47483 : Forces 14 118 12 [1,6,10,0,0,9,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85889⟩, step85890⟩, True.intro⟩, True.intro⟩, step85891⟩, True.intro⟩, True.intro⟩, step85892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47484 : Forces 14 118 12 [1,6,10,0,0,9,4,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25620 : Forces 14 118 11 [1,6,10,0,0,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47480⟩, step47481⟩, True.intro⟩, True.intro⟩, step47482⟩, step47483⟩, True.intro⟩, step47484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25621 : Forces 14 118 11 [1,6,0,10,0,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(385,p 0x6cd5a8daa520e250622394834518828c2),(192,p 0x6cd5a8caa520e25062239482c418820c2),(192,p 0x6cd5a8caa520e25061e39482c418820c2),(385,p 0x6cd5a8aaa4a0e21061e314824418820c2),(192,p 0x6cd5a8aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step47485 : Forces 14 118 12 [1,6,0,0,10,9,4,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step85893 : Forces 14 118 13 [1,6,11,0,10,9,4,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85894 : Forces 14 118 13 [1,6,11,12,10,9,4,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step160517 : Forces 14 118 15 [1,6,11,0,10,9,4,12,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160518 : Forces 14 118 15 [1,6,11,14,10,9,4,12,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step173623 : Forces 14 118 16 [1,6,11,0,10,9,4,12,14,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173624 : Forces 14 118 16 [1,6,11,15,10,9,4,12,14,8,0,2,3] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step173625 : Forces 14 118 16 [1,6,11,0,10,9,4,12,14,8,15,2,3] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step160519 : Forces 14 118 15 [1,6,11,0,10,9,4,12,14,8,0,2,3] [] Required := by
  refine splitGap ?_ step173623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160520 : Forces 14 118 15 [1,6,11,0,10,9,4,12,0,8,14,2,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step132514 : Forces 14 118 14 [1,6,11,0,10,9,4,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160519⟩, True.intro⟩, step160520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85895 : Forces 14 118 13 [1,6,11,0,10,9,4,12,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132514
  decide +kernel

theorem step160521 : Forces 14 118 15 [1,6,11,0,10,9,4,0,12,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160522 : Forces 14 118 15 [1,6,11,14,10,9,4,0,12,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step160523 : Forces 14 118 15 [1,6,11,0,10,9,4,14,12,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step160524 : Forces 14 118 15 [1,6,11,0,10,9,4,0,12,8,14,2,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step132515 : Forces 14 118 14 [1,6,11,0,10,9,4,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step160521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160523⟩, True.intro⟩, True.intro⟩, step160524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85896 : Forces 14 118 13 [1,6,11,0,10,9,4,0,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132515
  decide +kernel

theorem step85897 : Forces 14 118 13 [1,6,11,0,10,9,4,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47486 : Forces 14 118 12 [1,6,11,0,10,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85895⟩, step85896⟩, True.intro⟩, step85897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47487 : Forces 14 118 12 [1,6,0,11,10,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d52907128308414420834518828c2),(111,p 0x1b356a36a948389418420a2c418820c2),(333,p 0x1b356a329928388418420a2c418820c2),(56,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step47488 : Forces 14 118 12 [1,6,0,0,10,9,4,11,0,8,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a2e5250292712930f2c418820c2),(1,p 0xd9ab515292812938d24418820c2),(1,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step47489 : Forces 14 118 12 [1,6,0,0,10,9,4,0,11,8,0,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step47490 : Forces 14 118 12 [1,6,0,0,10,9,4,0,0,8,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25622 : Forces 14 118 11 [1,6,0,0,10,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47486⟩, step47487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47488⟩, step47489⟩, True.intro⟩, step47490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25623 : Forces 14 118 11 [1,6,0,0,0,9,4,10,0,8,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8a94940a49c4a4c44f2c418820c2),(333,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(333,p 0x366ad454a4a04a4e3cb24418820c2),(334,p 0x366ad45494a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step25624 : Forces 14 118 11 [1,6,0,0,0,9,4,0,10,8,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step25625 : Forces 14 118 11 [1,6,0,0,0,9,4,0,0,8,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e3491c318818c2),(1,p 0x54842069218c6)] ?_
  decide +kernel

theorem step13417 : Forces 14 118 10 [1,6,0,0,0,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25620⟩, step25621⟩, step25622⟩, True.intro⟩, True.intro⟩, step25623⟩, step25624⟩, True.intro⟩, step25625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25626 : Forces 14 118 11 [1,6,0,0,0,0,4,9,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step25627 : Forces 14 118 11 [1,6,10,0,0,0,4,9,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25628 : Forces 14 118 11 [1,6,0,10,0,0,4,9,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step47491 : Forces 14 118 12 [1,6,0,0,10,0,4,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47492 : Forces 14 118 12 [1,6,11,0,10,0,4,9,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47493 : Forces 14 118 12 [1,6,0,11,10,0,4,9,0,8,0,2,3] [] Required := by
  refine priced 10002 [(638,p 0x366ad46ca4a0524e4c831439882c518828c2),(213,p 0x366ad464a4a0524e44831439882c518828c2),(213,p 0x366ad454a4a04a4e44831431882c418820c2),(213,p 0x1b356a2a4a50252722398a24318818c2)] ?_
  decide +kernel

theorem step47494 : Forces 14 118 12 [1,6,0,0,10,11,4,9,0,8,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a2e5250292712930f2c418820c2),(1,p 0xd9ab515292812938d24418820c2),(1,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step47495 : Forces 14 118 12 [1,6,0,0,10,0,4,9,11,8,0,2,3] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a4990628f2c518828c2),(1,p 0xd9ab50c5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step47496 : Forces 14 118 12 [1,6,0,0,10,0,4,9,0,8,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25629 : Forces 14 118 11 [1,6,0,0,10,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step47491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47492⟩, step47493⟩, True.intro⟩, step47494⟩, True.intro⟩, True.intro⟩, step47495⟩, True.intro⟩, step47496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25630 : Forces 14 118 11 [1,6,0,0,0,10,4,9,0,8,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8a94940a49c4a4c44f2c418820c2),(333,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(333,p 0x366ad454a4a04a4e3cb24418820c2),(334,p 0x366ad45494a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step25631 : Forces 14 118 11 [1,6,0,0,0,0,4,9,10,8,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step25632 : Forces 14 118 11 [1,6,0,0,0,0,4,9,0,8,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b292814939344f2c518828c2),(357,p 0x1525281293913cb24418820c2),(358,p 0x1525281293913cb24318818c2)] ?_
  decide +kernel

theorem step13418 : Forces 14 118 10 [1,6,0,0,0,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25627⟩, step25628⟩, step25629⟩, step25630⟩, True.intro⟩, True.intro⟩, step25631⟩, True.intro⟩, step25632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13419 : Forces 14 118 10 [1,6,0,0,0,0,4,0,9,8,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13420 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,8,9,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step6350 : Forces 14 118 9 [1,6,0,0,0,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step13413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13414⟩, step13415⟩, step13416⟩, step13417⟩, True.intro⟩, step13418⟩, step13419⟩, True.intro⟩, step13420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6351 : Forces 14 118 9 [1,6,0,0,0,0,4,0,0,0,8,2,3] [] Required := by
  refine priced 9 [(1,p 0xdb299283913cd2c418820c2),(1,p 0x154d121071e59218c6),(1,p 0x154d121071a59218c6),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step2748 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f1883162882),(2,p 0x36daaa9283913cd1083122082),(2,p 0xdaa9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
