import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21276 : Forces 14 118 10 [1,7,0,0,0,0,4,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step39566 : Forces 14 118 11 [1,7,9,0,0,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step39567 : Forces 14 118 11 [1,7,9,10,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step75626 : Forces 14 118 12 [1,7,9,0,10,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75627 : Forces 14 118 12 [1,7,9,11,10,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step123284 : Forces 14 118 13 [1,7,9,0,10,11,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123285 : Forces 14 118 13 [1,7,9,12,10,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123286 : Forces 14 118 13 [1,7,9,0,10,11,4,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155884 : Forces 14 118 14 [1,7,9,0,10,11,4,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155885 : Forces 14 118 14 [1,7,9,13,10,11,4,0,12,6,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155886 : Forces 14 118 14 [1,7,9,0,10,11,4,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step155887 : Forces 14 118 14 [1,7,9,0,10,11,4,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123287 : Forces 14 118 13 [1,7,9,0,10,11,4,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step155884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155886⟩, True.intro⟩, True.intro⟩, step155887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123288 : Forces 14 118 13 [1,7,9,0,10,11,4,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75628 : Forces 14 118 12 [1,7,9,0,10,11,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123286⟩, step123287⟩, True.intro⟩, step123288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123289 : Forces 14 118 13 [1,7,9,0,10,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123290 : Forces 14 118 13 [1,7,9,12,10,0,4,11,0,6,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x366ad45ca4a0524e4c83143988),(1034,p 0x1b356a2a5250252722398a),(345,p 0x1b2d6a2a5250252722398a)] ?_
  decide +kernel

theorem step123291 : Forces 14 118 13 [1,7,9,0,10,12,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step123292 : Forces 14 118 13 [1,7,9,0,10,0,4,11,12,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254831478a41852082902),(1,p 0x6cd5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step123293 : Forces 14 118 13 [1,7,9,0,10,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75629 : Forces 14 118 12 [1,7,9,0,10,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123290⟩, True.intro⟩, step123291⟩, True.intro⟩, True.intro⟩, step123292⟩, True.intro⟩, step123293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75630 : Forces 14 118 12 [1,7,9,0,10,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75631 : Forces 14 118 12 [1,7,9,0,10,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39568 : Forces 14 118 11 [1,7,9,0,10,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75627⟩, True.intro⟩, step75628⟩, True.intro⟩, step75629⟩, step75630⟩, True.intro⟩, step75631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75632 : Forces 14 118 12 [1,7,9,0,0,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step75633 : Forces 14 118 12 [1,7,9,11,0,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad46d529071283111ca40c51852882942),(666,p 0x6cd5a8aaa4a0e21061e2948)] ?_
  decide +kernel

theorem step123294 : Forces 14 118 13 [1,7,9,0,11,10,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123295 : Forces 14 118 13 [1,7,9,12,11,10,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123296 : Forces 14 118 13 [1,7,9,0,11,10,4,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155888 : Forces 14 118 14 [1,7,9,0,11,10,4,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155889 : Forces 14 118 14 [1,7,9,13,11,10,4,0,12,6,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155890 : Forces 14 118 14 [1,7,9,0,11,10,4,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step155891 : Forces 14 118 14 [1,7,9,0,11,10,4,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123297 : Forces 14 118 13 [1,7,9,0,11,10,4,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step155888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155890⟩, True.intro⟩, True.intro⟩, step155891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123298 : Forces 14 118 13 [1,7,9,0,11,10,4,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75634 : Forces 14 118 12 [1,7,9,0,11,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123296⟩, step123297⟩, True.intro⟩, step123298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123299 : Forces 14 118 13 [1,7,9,0,0,10,4,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step123300 : Forces 14 118 13 [1,7,9,12,0,10,4,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step155892 : Forces 14 118 14 [1,7,9,0,12,10,4,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155893 : Forces 14 118 14 [1,7,9,13,12,10,4,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step155894 : Forces 14 118 14 [1,7,9,0,12,10,4,11,13,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a858a41842082102)] ?_
  decide +kernel

theorem step155895 : Forces 14 118 14 [1,7,9,0,12,10,4,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step123301 : Forces 14 118 13 [1,7,9,0,12,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step155892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155894⟩, True.intro⟩, step155895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123302 : Forces 14 118 13 [1,7,9,0,0,10,4,11,12,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2258841842082102),(1666,p 0x162108)] ?_
  decide +kernel

theorem step123303 : Forces 14 118 13 [1,7,9,0,0,10,4,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75635 : Forces 14 118 12 [1,7,9,0,0,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123300⟩, step123301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123302⟩, True.intro⟩, step123303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75636 : Forces 14 118 12 [1,7,9,0,0,10,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75637 : Forces 14 118 12 [1,7,9,0,0,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39569 : Forces 14 118 11 [1,7,9,0,0,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75633⟩, step75634⟩, True.intro⟩, True.intro⟩, step75635⟩, step75636⟩, True.intro⟩, step75637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39570 : Forces 14 118 11 [1,7,9,0,0,0,4,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step39571 : Forces 14 118 11 [1,7,9,0,0,0,4,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step39572 : Forces 14 118 11 [1,7,9,0,0,0,4,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step21277 : Forces 14 118 10 [1,7,9,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39567⟩, step39568⟩, step39569⟩, True.intro⟩, step39570⟩, step39571⟩, True.intro⟩, step39572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21278 : Forces 14 118 10 [1,7,0,9,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step39573 : Forces 14 118 11 [1,7,0,0,9,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75638 : Forces 14 118 12 [1,7,10,0,9,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75639 : Forces 14 118 12 [1,7,10,11,9,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c99062873103186),(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step123304 : Forces 14 118 13 [1,7,10,0,9,11,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123305 : Forces 14 118 13 [1,7,10,12,9,11,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(427,p 0x366ad46d529071483094144208),(86,p 0x1b356a36a948389418420a),(85,p 0x1b356a2ea928389418420a),(684,p 0xd9ab5174c941c420c)] ?_
  decide +kernel

theorem step155896 : Forces 14 118 14 [1,7,10,0,9,11,4,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155897 : Forces 14 118 14 [1,7,10,13,9,11,4,12,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step171391 : Forces 14 118 15 [1,7,10,0,9,11,4,12,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step171392 : Forces 14 118 15 [1,7,10,14,9,11,4,12,13,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step171393 : Forces 14 118 15 [1,7,10,0,9,11,4,12,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155898 : Forces 14 118 14 [1,7,10,0,9,11,4,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step171391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155899 : Forces 14 118 14 [1,7,10,0,9,11,4,12,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step123306 : Forces 14 118 13 [1,7,10,0,9,11,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step155896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155898⟩, True.intro⟩, step155899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123307 : Forces 14 118 13 [1,7,10,0,9,11,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123308 : Forces 14 118 13 [1,7,10,0,9,11,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75640 : Forces 14 118 12 [1,7,10,0,9,11,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123306⟩, step123307⟩, True.intro⟩, step123308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123309 : Forces 14 118 13 [1,7,10,0,9,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123310 : Forces 14 118 13 [1,7,10,12,9,0,4,11,0,6,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step155900 : Forces 14 118 14 [1,7,10,0,9,12,4,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155901 : Forces 14 118 14 [1,7,10,13,9,12,4,11,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step171394 : Forces 14 118 15 [1,7,10,0,9,12,4,11,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step171395 : Forces 14 118 15 [1,7,10,14,9,12,4,11,13,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step171396 : Forces 14 118 15 [1,7,10,0,9,12,4,11,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155902 : Forces 14 118 14 [1,7,10,0,9,12,4,11,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step171394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155903 : Forces 14 118 14 [1,7,10,0,9,12,4,11,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step123311 : Forces 14 118 13 [1,7,10,0,9,12,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step155900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155902⟩, True.intro⟩, step155903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123312 : Forces 14 118 13 [1,7,10,0,9,0,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123313 : Forces 14 118 13 [1,7,10,0,9,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75641 : Forces 14 118 12 [1,7,10,0,9,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123310⟩, True.intro⟩, step123311⟩, True.intro⟩, True.intro⟩, step123312⟩, True.intro⟩, step123313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75642 : Forces 14 118 12 [1,7,10,0,9,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step75643 : Forces 14 118 12 [1,7,10,0,9,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step39574 : Forces 14 118 11 [1,7,10,0,9,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75639⟩, True.intro⟩, step75640⟩, True.intro⟩, step75641⟩, step75642⟩, True.intro⟩, step75643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39575 : Forces 14 118 11 [1,7,0,10,9,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step75644 : Forces 14 118 12 [1,7,0,0,9,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step75645 : Forces 14 118 12 [1,7,11,0,9,10,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step75646 : Forces 14 118 12 [1,7,0,11,9,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75647 : Forces 14 118 12 [1,7,0,0,9,10,4,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1b356a2e5250292712930f2c418820c2),(217,p 0xd9ab515292814938f2c418820c2),(435,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75648 : Forces 14 118 12 [1,7,0,0,9,10,4,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e250610828f3c518828c2),(833,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75649 : Forces 14 118 12 [1,7,0,0,9,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39576 : Forces 14 118 11 [1,7,0,0,9,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75645⟩, step75646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75647⟩, step75648⟩, True.intro⟩, step75649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75650 : Forces 14 118 12 [1,7,0,0,9,0,4,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123314 : Forces 14 118 13 [1,7,11,0,9,0,4,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123315 : Forces 14 118 13 [1,7,11,12,9,0,4,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step123316 : Forces 14 118 13 [1,7,11,0,9,12,4,10,0,6,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0xd9ab517292814938949868a41842082102),(967,p 0x6cd5a8a94940a49c68a41842082102),(323,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step123317 : Forces 14 118 13 [1,7,11,0,9,0,4,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step123318 : Forces 14 118 13 [1,7,11,0,9,0,4,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step75651 : Forces 14 118 12 [1,7,11,0,9,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123315⟩, True.intro⟩, step123316⟩, True.intro⟩, True.intro⟩, step123317⟩, True.intro⟩, step123318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75652 : Forces 14 118 12 [1,7,0,11,9,0,4,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step75653 : Forces 14 118 12 [1,7,0,0,9,11,4,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1b356a2e5250292712930f2c418820c2),(217,p 0xd9ab515292814938f2c418820c2),(435,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75654 : Forces 14 118 12 [1,7,0,0,9,0,4,10,11,6,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75655 : Forces 14 118 12 [1,7,0,0,9,0,4,10,0,6,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39577 : Forces 14 118 11 [1,7,0,0,9,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75651⟩, step75652⟩, True.intro⟩, step75653⟩, True.intro⟩, True.intro⟩, step75654⟩, True.intro⟩, step75655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39578 : Forces 14 118 11 [1,7,0,0,9,0,4,0,10,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41c990628f34518828c2),(527,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step39579 : Forces 14 118 11 [1,7,0,0,9,0,4,0,0,6,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21279 : Forces 14 118 10 [1,7,0,0,9,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39574⟩, step39575⟩, True.intro⟩, step39576⟩, True.intro⟩, step39577⟩, step39578⟩, True.intro⟩, step39579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39580 : Forces 14 118 11 [1,7,0,0,0,9,4,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step75656 : Forces 14 118 12 [1,7,10,0,0,9,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step123319 : Forces 14 118 13 [1,7,10,11,0,9,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step123320 : Forces 14 118 13 [1,7,10,11,12,9,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123321 : Forces 14 118 13 [1,7,10,11,0,9,4,12,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8a94940a49c4a4c4472902946),(1111,p 0x1b356a2a525025271e3148),(555,p 0x4a52)] ?_
  decide +kernel

theorem step123322 : Forces 14 118 13 [1,7,10,11,0,9,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123323 : Forces 14 118 13 [1,7,10,11,0,9,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75657 : Forces 14 118 12 [1,7,10,11,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123320⟩, True.intro⟩, True.intro⟩, step123321⟩, step123322⟩, True.intro⟩, step123323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123324 : Forces 14 118 13 [1,7,10,0,11,9,4,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step123325 : Forces 14 118 13 [1,7,10,12,11,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(427,p 0x366ad46d529071483094144208),(86,p 0x1b356a36a948389418420a),(85,p 0x1b356a2ea928389418420a),(684,p 0xd9ab5174c941c420c)] ?_
  decide +kernel

theorem step171397 : Forces 14 118 15 [1,7,10,0,11,9,4,12,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171398 : Forces 14 118 15 [1,7,10,14,11,9,4,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step171399 : Forces 14 118 15 [1,7,10,0,11,9,4,12,14,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step171400 : Forces 14 118 15 [1,7,10,0,11,9,4,12,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155904 : Forces 14 118 14 [1,7,10,0,11,9,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step171397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171399⟩, True.intro⟩, step171400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123326 : Forces 14 118 13 [1,7,10,0,11,9,4,12,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155904
  decide +kernel

theorem step123327 : Forces 14 118 13 [1,7,10,0,11,9,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123328 : Forces 14 118 13 [1,7,10,0,11,9,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75658 : Forces 14 118 12 [1,7,10,0,11,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123326⟩, step123327⟩, True.intro⟩, step123328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123329 : Forces 14 118 13 [1,7,10,0,0,9,4,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step123330 : Forces 14 118 13 [1,7,10,12,0,9,4,11,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8a94940a49c4a4c4472902946),(1111,p 0x1b356a2a525025271e3148),(555,p 0x4a52)] ?_
  decide +kernel

theorem step171401 : Forces 14 118 15 [1,7,10,0,12,9,4,11,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171402 : Forces 14 118 15 [1,7,10,14,12,9,4,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171403 : Forces 14 118 15 [1,7,10,0,12,9,4,11,14,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step171404 : Forces 14 118 15 [1,7,10,0,12,9,4,11,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155905 : Forces 14 118 14 [1,7,10,0,12,9,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step171401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171403⟩, True.intro⟩, step171404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123331 : Forces 14 118 13 [1,7,10,0,12,9,4,11,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155905
  decide +kernel

theorem step123332 : Forces 14 118 13 [1,7,10,0,0,9,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123333 : Forces 14 118 13 [1,7,10,0,0,9,4,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75659 : Forces 14 118 12 [1,7,10,0,0,9,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step123329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123330⟩, step123331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123332⟩, True.intro⟩, step123333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75660 : Forces 14 118 12 [1,7,10,0,0,9,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step75661 : Forces 14 118 12 [1,7,10,0,0,9,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step39581 : Forces 14 118 11 [1,7,10,0,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75657⟩, step75658⟩, True.intro⟩, True.intro⟩, step75659⟩, step75660⟩, True.intro⟩, step75661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75662 : Forces 14 118 12 [1,7,0,10,0,9,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step75663 : Forces 14 118 12 [1,7,11,10,0,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(227,p 0x366ad46d529071483111ca40c51852882942),(228,p 0x366ad46d529071283111ca40c51852882942),(227,p 0xd9ab51954a41c420c3c72902946),(682,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step75664 : Forces 14 118 12 [1,7,0,10,11,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75665 : Forces 14 118 12 [1,7,0,10,0,9,4,11,0,6,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step75666 : Forces 14 118 12 [1,7,0,10,0,9,4,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e25062239483c518828c2),(833,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step75667 : Forces 14 118 12 [1,7,0,10,0,9,4,0,0,6,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e25062239482c418820c2),(140,p 0xdaa4a0e21061e394824418820c2),(282,p 0xbaa4a0e21061e314824418820c2),(282,p 0xaaa4a0e21061e314824418820c2),(141,p 0xaa64a0e21061e314824418820c2),(281,p 0xaa6420e21061e314824318818c2),(282,p 0x1544841c394a1c318818c2)] ?_
  decide +kernel

theorem step39582 : Forces 14 118 11 [1,7,0,10,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75663⟩, True.intro⟩, step75664⟩, True.intro⟩, True.intro⟩, step75665⟩, step75666⟩, True.intro⟩, step75667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75668 : Forces 14 118 12 [1,7,0,0,10,9,4,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step75669 : Forces 14 118 12 [1,7,11,0,10,9,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step75670 : Forces 14 118 12 [1,7,0,11,10,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75671 : Forces 14 118 12 [1,7,0,0,10,9,4,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1b356a2e5250292712930f2c418820c2),(217,p 0xd9ab515292814938f2c418820c2),(435,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75672 : Forces 14 118 12 [1,7,0,0,10,9,4,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e250610828f3c518828c2),(833,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75673 : Forces 14 118 12 [1,7,0,0,10,9,4,0,0,6,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e250610828f2c418820c2),(140,p 0x6d5250710830f24418820c2),(282,p 0x5d5250710830d24418820c2),(282,p 0x555250710830d24418820c2),(141,p 0x553250710830d24418820c2),(281,p 0x553210710830d24318818c2),(282,p 0x2a89083891c318818c2)] ?_
  decide +kernel

theorem step39583 : Forces 14 118 11 [1,7,0,0,10,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step75668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75669⟩, step75670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75671⟩, step75672⟩, True.intro⟩, step75673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39584 : Forces 14 118 11 [1,7,0,0,0,9,4,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step39585 : Forces 14 118 11 [1,7,0,0,0,9,4,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step39586 : Forces 14 118 11 [1,7,0,0,0,9,4,0,0,6,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21280 : Forces 14 118 10 [1,7,0,0,0,9,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39581⟩, step39582⟩, step39583⟩, True.intro⟩, True.intro⟩, step39584⟩, step39585⟩, True.intro⟩, step39586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21281 : Forces 14 118 10 [1,7,0,0,0,0,4,9,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step21282 : Forces 14 118 10 [1,7,0,0,0,0,4,0,9,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4b94839344f34518828c2),(527,p 0xd9ab50d5a4a94839344f2c418820c2)] ?_
  decide +kernel

theorem step21283 : Forces 14 118 10 [1,7,0,0,0,0,4,0,0,6,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step11386 : Forces 14 118 9 [1,7,0,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21277⟩, step21278⟩, step21279⟩, step21280⟩, True.intro⟩, step21281⟩, step21282⟩, True.intro⟩, step21283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4820 : Forces 14 118 8 [1,7,0,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11386
  decide +kernel

end Pure14L118
