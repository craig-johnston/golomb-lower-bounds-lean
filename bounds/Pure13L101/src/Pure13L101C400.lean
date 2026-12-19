import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59436 : Forces 13 101 10 [1,5,0,0,0,0,2,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step111854 : Forces 13 101 11 [1,5,9,0,0,0,2,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step179515 : Forces 13 101 12 [1,5,9,10,0,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step267473 : Forces 13 101 13 [1,5,9,10,11,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267474 : Forces 13 101 13 [1,5,9,10,11,12,2,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267475 : Forces 13 101 13 [1,5,9,10,11,0,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267476 : Forces 13 101 13 [1,5,9,10,11,0,2,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179516 : Forces 13 101 12 [1,5,9,10,11,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267474⟩, True.intro⟩, step267475⟩, True.intro⟩, step267476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267477 : Forces 13 101 13 [1,5,9,10,0,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step267478 : Forces 13 101 13 [1,5,9,10,12,11,2,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step267479 : Forces 13 101 13 [1,5,9,10,0,11,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267480 : Forces 13 101 13 [1,5,9,10,0,11,2,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179517 : Forces 13 101 12 [1,5,9,10,0,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267478⟩, True.intro⟩, True.intro⟩, step267479⟩, True.intro⟩, step267480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179518 : Forces 13 101 12 [1,5,9,10,0,0,2,11,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step179519 : Forces 13 101 12 [1,5,9,10,0,0,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111855 : Forces 13 101 11 [1,5,9,10,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179516⟩, step179517⟩, True.intro⟩, step179518⟩, True.intro⟩, step179519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179520 : Forces 13 101 12 [1,5,9,0,10,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267481 : Forces 13 101 13 [1,5,9,11,10,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267482 : Forces 13 101 13 [1,5,9,11,10,12,2,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267483 : Forces 13 101 13 [1,5,9,11,10,0,2,12,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step267484 : Forces 13 101 13 [1,5,9,11,10,0,2,0,8,12,4,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step179521 : Forces 13 101 12 [1,5,9,11,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267482⟩, True.intro⟩, step267483⟩, True.intro⟩, step267484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267485 : Forces 13 101 13 [1,5,9,0,10,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267486 : Forces 13 101 13 [1,5,9,12,10,11,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267487 : Forces 13 101 13 [1,5,9,0,10,11,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267488 : Forces 13 101 13 [1,5,9,0,10,11,2,0,8,12,4,3] [] Required := by
  refine priced 10001 [(833,p 0x992838841868841842082102),(834,p 0x992838841858841842082102),(833,p 0x44841c2108)] ?_
  decide +kernel

theorem step179522 : Forces 13 101 12 [1,5,9,0,10,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267487⟩, True.intro⟩, step267488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267489 : Forces 13 101 13 [1,5,9,0,10,0,2,11,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267490 : Forces 13 101 13 [1,5,9,12,10,0,2,11,8,0,4,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step267491 : Forces 13 101 13 [1,5,9,0,10,12,2,11,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267492 : Forces 13 101 13 [1,5,9,0,10,0,2,11,8,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179523 : Forces 13 101 12 [1,5,9,0,10,0,2,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step267489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267490⟩, True.intro⟩, step267491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179524 : Forces 13 101 12 [1,5,9,0,10,0,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111856 : Forces 13 101 11 [1,5,9,0,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179521⟩, True.intro⟩, step179522⟩, True.intro⟩, step179523⟩, True.intro⟩, step179524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179525 : Forces 13 101 12 [1,5,9,0,0,10,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step357129 : Forces 13 101 14 [1,5,9,11,0,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357130 : Forces 13 101 14 [1,5,9,11,13,10,2,0,8,0,4,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step357131 : Forces 13 101 14 [1,5,9,11,0,10,2,13,8,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step357132 : Forces 13 101 14 [1,5,9,11,0,10,2,0,8,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267493 : Forces 13 101 13 [1,5,9,11,0,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357130⟩, True.intro⟩, True.intro⟩, step357131⟩, True.intro⟩, step357132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179526 : Forces 13 101 12 [1,5,9,11,0,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267493
  decide +kernel

theorem step357133 : Forces 13 101 14 [1,5,9,0,11,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step445060 : Forces 13 101 17 [1,5,9,13,11,10,2,0,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445061 : Forces 13 101 17 [1,5,9,13,11,10,2,16,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step445062 : Forces 13 101 17 [1,5,9,13,11,10,2,0,8,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433784 : Forces 13 101 16 [1,5,9,13,11,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step445060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445061⟩, True.intro⟩, step445062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407956 : Forces 13 101 15 [1,5,9,13,11,10,2,0,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433784
  decide +kernel

theorem step357134 : Forces 13 101 14 [1,5,9,13,11,10,2,0,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step407956
  decide +kernel

theorem step357135 : Forces 13 101 14 [1,5,9,0,11,10,2,13,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357136 : Forces 13 101 14 [1,5,9,0,11,10,2,0,8,13,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step267494 : Forces 13 101 13 [1,5,9,0,11,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357135⟩, True.intro⟩, step357136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179527 : Forces 13 101 12 [1,5,9,0,11,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267494
  decide +kernel

theorem step179528 : Forces 13 101 12 [1,5,9,0,0,10,2,11,8,0,4,3] [] Required := by
  refine priced 10002 [(741,p 0x64c524629031472278a41842082102),(370,p 0x314a162108),(3704,p 0x162108)] ?_
  decide +kernel

theorem step179529 : Forces 13 101 12 [1,5,9,0,0,10,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111857 : Forces 13 101 11 [1,5,9,0,0,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179526⟩, step179527⟩, True.intro⟩, True.intro⟩, step179528⟩, True.intro⟩, step179529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179530 : Forces 13 101 12 [1,5,9,0,0,0,2,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step179531 : Forces 13 101 12 [1,5,9,11,0,0,2,10,8,0,4,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step357137 : Forces 13 101 14 [1,5,9,0,11,0,2,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step445063 : Forces 13 101 17 [1,5,9,13,11,0,2,10,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step445064 : Forces 13 101 17 [1,5,9,13,11,16,2,10,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step445065 : Forces 13 101 17 [1,5,9,13,11,0,2,10,8,16,4,3] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step433785 : Forces 13 101 16 [1,5,9,13,11,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step445063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407957 : Forces 13 101 15 [1,5,9,13,11,0,2,10,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433785
  decide +kernel

theorem step357138 : Forces 13 101 14 [1,5,9,13,11,0,2,10,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step407957
  decide +kernel

theorem step357139 : Forces 13 101 14 [1,5,9,0,11,13,2,10,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step357140 : Forces 13 101 14 [1,5,9,0,11,0,2,10,8,13,4,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step267495 : Forces 13 101 13 [1,5,9,0,11,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step357137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357138⟩, True.intro⟩, step357139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179532 : Forces 13 101 12 [1,5,9,0,11,0,2,10,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267495
  decide +kernel

theorem step179533 : Forces 13 101 12 [1,5,9,0,0,11,2,10,8,0,4,3] [] Required := by
  refine priced 10002 [(741,p 0x64c524629031472278a41842082102),(370,p 0x314a162108),(3704,p 0x162108)] ?_
  decide +kernel

theorem step179534 : Forces 13 101 12 [1,5,9,0,0,0,2,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111858 : Forces 13 101 11 [1,5,9,0,0,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step179530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179531⟩, step179532⟩, step179533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111859 : Forces 13 101 11 [1,5,9,0,0,0,2,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step59437 : Forces 13 101 10 [1,5,9,0,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step111854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111855⟩, step111856⟩, step111857⟩, True.intro⟩, step111858⟩, True.intro⟩, step111859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111860 : Forces 13 101 11 [1,5,0,9,0,0,2,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179535 : Forces 13 101 12 [1,5,10,9,0,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step267496 : Forces 13 101 13 [1,5,10,9,11,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267497 : Forces 13 101 13 [1,5,10,9,11,12,2,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step267498 : Forces 13 101 13 [1,5,10,9,11,0,2,12,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step267499 : Forces 13 101 13 [1,5,10,9,11,0,2,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179536 : Forces 13 101 12 [1,5,10,9,11,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267497⟩, True.intro⟩, step267498⟩, True.intro⟩, step267499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267500 : Forces 13 101 13 [1,5,10,9,0,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step267501 : Forces 13 101 13 [1,5,10,9,12,11,2,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step267502 : Forces 13 101 13 [1,5,10,9,0,11,2,12,8,0,4,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step267503 : Forces 13 101 13 [1,5,10,9,0,11,2,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179537 : Forces 13 101 12 [1,5,10,9,0,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267501⟩, True.intro⟩, True.intro⟩, step267502⟩, True.intro⟩, step267503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179538 : Forces 13 101 12 [1,5,10,9,0,0,2,11,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step179539 : Forces 13 101 12 [1,5,10,9,0,0,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111861 : Forces 13 101 11 [1,5,10,9,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179536⟩, step179537⟩, True.intro⟩, step179538⟩, True.intro⟩, step179539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179540 : Forces 13 101 12 [1,5,0,9,10,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267504 : Forces 13 101 13 [1,5,11,9,10,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267505 : Forces 13 101 13 [1,5,11,9,10,12,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267506 : Forces 13 101 13 [1,5,11,9,10,0,2,12,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step267507 : Forces 13 101 13 [1,5,11,9,10,0,2,0,8,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179541 : Forces 13 101 12 [1,5,11,9,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267505⟩, True.intro⟩, step267506⟩, True.intro⟩, step267507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267508 : Forces 13 101 13 [1,5,0,9,10,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267509 : Forces 13 101 13 [1,5,12,9,10,11,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step433786 : Forces 13 101 16 [1,5,0,9,10,11,2,12,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433787 : Forces 13 101 16 [1,5,15,9,10,11,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step433788 : Forces 13 101 16 [1,5,0,9,10,11,2,12,8,15,4,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step407958 : Forces 13 101 15 [1,5,0,9,10,11,2,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step433786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357141 : Forces 13 101 14 [1,5,0,9,10,11,2,12,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407958
  decide +kernel

theorem step267510 : Forces 13 101 13 [1,5,0,9,10,11,2,12,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step357141
  decide +kernel

theorem step267511 : Forces 13 101 13 [1,5,0,9,10,11,2,0,8,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179542 : Forces 13 101 12 [1,5,0,9,10,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267510⟩, True.intro⟩, step267511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179543 : Forces 13 101 12 [1,5,0,9,10,0,2,11,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179544 : Forces 13 101 12 [1,5,0,9,10,0,2,0,8,11,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111862 : Forces 13 101 11 [1,5,0,9,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179541⟩, True.intro⟩, True.intro⟩, step179542⟩, True.intro⟩, step179543⟩, True.intro⟩, step179544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179545 : Forces 13 101 12 [1,5,0,9,0,10,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step357142 : Forces 13 101 14 [1,5,11,9,0,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357143 : Forces 13 101 14 [1,5,11,9,13,10,2,0,8,0,4,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step357144 : Forces 13 101 14 [1,5,11,9,0,10,2,13,8,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step357145 : Forces 13 101 14 [1,5,11,9,0,10,2,0,8,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267512 : Forces 13 101 13 [1,5,11,9,0,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357143⟩, True.intro⟩, True.intro⟩, step357144⟩, True.intro⟩, step357145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179546 : Forces 13 101 12 [1,5,11,9,0,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267512
  decide +kernel

theorem step357146 : Forces 13 101 14 [1,5,0,9,11,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407959 : Forces 13 101 15 [1,5,13,9,11,10,2,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407960 : Forces 13 101 15 [1,5,13,9,11,10,2,14,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407961 : Forces 13 101 15 [1,5,13,9,11,10,2,0,8,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step357147 : Forces 13 101 14 [1,5,13,9,11,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407960⟩, True.intro⟩, step407961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357148 : Forces 13 101 14 [1,5,0,9,11,10,2,13,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357149 : Forces 13 101 14 [1,5,0,9,11,10,2,0,8,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267513 : Forces 13 101 13 [1,5,0,9,11,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357148⟩, True.intro⟩, step357149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179547 : Forces 13 101 12 [1,5,0,9,11,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267513
  decide +kernel

theorem step407962 : Forces 13 101 15 [1,5,0,9,0,10,2,11,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407963 : Forces 13 101 15 [1,5,14,9,0,10,2,11,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407964 : Forces 13 101 15 [1,5,0,9,14,10,2,11,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407965 : Forces 13 101 15 [1,5,0,9,0,10,2,11,8,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step357150 : Forces 13 101 14 [1,5,0,9,0,10,2,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step407962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407963⟩, True.intro⟩, step407964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267514 : Forces 13 101 13 [1,5,0,9,0,10,2,11,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step357150
  decide +kernel

theorem step179548 : Forces 13 101 12 [1,5,0,9,0,10,2,11,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267514
  decide +kernel

theorem step357151 : Forces 13 101 14 [1,5,0,9,0,10,2,0,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357152 : Forces 13 101 14 [1,5,13,9,0,10,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357153 : Forces 13 101 14 [1,5,0,9,13,10,2,0,8,11,4,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step357154 : Forces 13 101 14 [1,5,0,9,0,10,2,13,8,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step267515 : Forces 13 101 13 [1,5,0,9,0,10,2,0,8,11,4,3] [] Required := by
  refine splitGap ?_ step357151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357152⟩, True.intro⟩, step357153⟩, True.intro⟩, True.intro⟩, step357154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179549 : Forces 13 101 12 [1,5,0,9,0,10,2,0,8,11,4,3] [] Required := by
  refine advance 5 7 ?_ step267515
  decide +kernel

theorem step111863 : Forces 13 101 11 [1,5,0,9,0,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179546⟩, True.intro⟩, step179547⟩, True.intro⟩, True.intro⟩, step179548⟩, True.intro⟩, step179549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179550 : Forces 13 101 12 [1,5,0,9,0,0,2,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step179551 : Forces 13 101 12 [1,5,11,9,0,0,2,10,8,0,4,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step179552 : Forces 13 101 12 [1,5,0,9,11,0,2,10,8,0,4,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step407966 : Forces 13 101 15 [1,5,0,9,0,11,2,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407967 : Forces 13 101 15 [1,5,14,9,0,11,2,10,8,0,4,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step407968 : Forces 13 101 15 [1,5,0,9,14,11,2,10,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407969 : Forces 13 101 15 [1,5,0,9,0,11,2,10,8,14,4,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step357155 : Forces 13 101 14 [1,5,0,9,0,11,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step407966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407967⟩, True.intro⟩, step407968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267516 : Forces 13 101 13 [1,5,0,9,0,11,2,10,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step357155
  decide +kernel

theorem step179553 : Forces 13 101 12 [1,5,0,9,0,11,2,10,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267516
  decide +kernel

theorem step179554 : Forces 13 101 12 [1,5,0,9,0,0,2,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111864 : Forces 13 101 11 [1,5,0,9,0,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step179550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179551⟩, True.intro⟩, step179552⟩, step179553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179555 : Forces 13 101 12 [1,5,0,9,0,0,2,0,8,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179556 : Forces 13 101 12 [1,5,11,9,0,0,2,0,8,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step267517 : Forces 13 101 13 [1,5,0,9,11,0,2,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267518 : Forces 13 101 13 [1,5,12,9,11,0,2,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267519 : Forces 13 101 13 [1,5,0,9,11,12,2,0,8,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267520 : Forces 13 101 13 [1,5,0,9,11,0,2,12,8,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step179557 : Forces 13 101 12 [1,5,0,9,11,0,2,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step267517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267518⟩, True.intro⟩, True.intro⟩, step267519⟩, True.intro⟩, step267520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267521 : Forces 13 101 13 [1,5,0,9,0,11,2,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step267522 : Forces 13 101 13 [1,5,12,9,0,11,2,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267523 : Forces 13 101 13 [1,5,0,9,12,11,2,0,8,10,4,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step267524 : Forces 13 101 13 [1,5,0,9,0,11,2,12,8,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step179558 : Forces 13 101 12 [1,5,0,9,0,11,2,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step267521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267522⟩, True.intro⟩, step267523⟩, True.intro⟩, True.intro⟩, step267524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179559 : Forces 13 101 12 [1,5,0,9,0,0,2,11,8,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111865 : Forces 13 101 11 [1,5,0,9,0,0,2,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step179555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179556⟩, True.intro⟩, step179557⟩, step179558⟩, True.intro⟩, step179559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59438 : Forces 13 101 10 [1,5,0,9,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step111860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111861⟩, True.intro⟩, step111862⟩, step111863⟩, True.intro⟩, step111864⟩, True.intro⟩, step111865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111866 : Forces 13 101 11 [1,5,0,0,9,0,2,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179560 : Forces 13 101 12 [1,5,10,0,9,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267525 : Forces 13 101 13 [1,5,10,11,9,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267526 : Forces 13 101 13 [1,5,10,11,9,12,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267527 : Forces 13 101 13 [1,5,10,11,9,0,2,12,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step267528 : Forces 13 101 13 [1,5,10,11,9,0,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179561 : Forces 13 101 12 [1,5,10,11,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267526⟩, True.intro⟩, step267527⟩, True.intro⟩, step267528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267529 : Forces 13 101 13 [1,5,10,0,9,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267530 : Forces 13 101 13 [1,5,10,12,9,11,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step267531 : Forces 13 101 13 [1,5,10,0,9,11,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step267532 : Forces 13 101 13 [1,5,10,0,9,11,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179562 : Forces 13 101 12 [1,5,10,0,9,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267531⟩, True.intro⟩, step267532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267533 : Forces 13 101 13 [1,5,10,0,9,0,2,11,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267534 : Forces 13 101 13 [1,5,10,12,9,0,2,11,8,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step267535 : Forces 13 101 13 [1,5,10,0,9,12,2,11,8,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step267536 : Forces 13 101 13 [1,5,10,0,9,0,2,11,8,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179563 : Forces 13 101 12 [1,5,10,0,9,0,2,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step267533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267534⟩, True.intro⟩, step267535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179564 : Forces 13 101 12 [1,5,10,0,9,0,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111867 : Forces 13 101 11 [1,5,10,0,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179561⟩, True.intro⟩, step179562⟩, True.intro⟩, step179563⟩, True.intro⟩, step179564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179565 : Forces 13 101 12 [1,5,0,10,9,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267537 : Forces 13 101 13 [1,5,11,10,9,0,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267538 : Forces 13 101 13 [1,5,11,10,9,12,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step357156 : Forces 13 101 14 [1,5,11,10,9,0,2,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step357157 : Forces 13 101 14 [1,5,11,10,9,13,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step357158 : Forces 13 101 14 [1,5,11,10,9,0,2,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step267539 : Forces 13 101 13 [1,5,11,10,9,0,2,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step357156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267540 : Forces 13 101 13 [1,5,11,10,9,0,2,0,8,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179566 : Forces 13 101 12 [1,5,11,10,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267538⟩, True.intro⟩, step267539⟩, True.intro⟩, step267540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267541 : Forces 13 101 13 [1,5,0,10,9,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267542 : Forces 13 101 13 [1,5,12,10,9,11,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step267543 : Forces 13 101 13 [1,5,0,10,9,11,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step267544 : Forces 13 101 13 [1,5,0,10,9,11,2,0,8,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179567 : Forces 13 101 12 [1,5,0,10,9,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267543⟩, True.intro⟩, step267544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179568 : Forces 13 101 12 [1,5,0,10,9,0,2,11,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179569 : Forces 13 101 12 [1,5,0,10,9,0,2,0,8,11,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111868 : Forces 13 101 11 [1,5,0,10,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179566⟩, True.intro⟩, True.intro⟩, step179567⟩, True.intro⟩, step179568⟩, True.intro⟩, step179569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179570 : Forces 13 101 12 [1,5,0,0,9,10,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step357159 : Forces 13 101 14 [1,5,11,0,9,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407970 : Forces 13 101 15 [1,5,11,13,9,10,2,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407971 : Forces 13 101 15 [1,5,11,13,9,10,2,14,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407972 : Forces 13 101 15 [1,5,11,13,9,10,2,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step357160 : Forces 13 101 14 [1,5,11,13,9,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407971⟩, True.intro⟩, step407972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357161 : Forces 13 101 14 [1,5,11,0,9,10,2,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step357162 : Forces 13 101 14 [1,5,11,0,9,10,2,0,8,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267545 : Forces 13 101 13 [1,5,11,0,9,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357161⟩, True.intro⟩, step357162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179571 : Forces 13 101 12 [1,5,11,0,9,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267545
  decide +kernel

theorem step357163 : Forces 13 101 14 [1,5,0,11,9,10,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357164 : Forces 13 101 14 [1,5,13,11,9,10,2,0,8,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357165 : Forces 13 101 14 [1,5,0,11,9,10,2,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step357166 : Forces 13 101 14 [1,5,0,11,9,10,2,0,8,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267546 : Forces 13 101 13 [1,5,0,11,9,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357165⟩, True.intro⟩, step357166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179572 : Forces 13 101 12 [1,5,0,11,9,10,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267546
  decide +kernel

theorem step179573 : Forces 13 101 12 [1,5,0,0,9,10,2,11,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179574 : Forces 13 101 12 [1,5,0,0,9,10,2,0,8,11,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step111869 : Forces 13 101 11 [1,5,0,0,9,10,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179571⟩, step179572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179573⟩, True.intro⟩, step179574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179575 : Forces 13 101 12 [1,5,0,0,9,0,2,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step357167 : Forces 13 101 14 [1,5,11,0,9,0,2,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407973 : Forces 13 101 15 [1,5,11,13,9,0,2,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407974 : Forces 13 101 15 [1,5,11,13,9,14,2,10,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step407975 : Forces 13 101 15 [1,5,11,13,9,0,2,10,8,14,4,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step357168 : Forces 13 101 14 [1,5,11,13,9,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step407973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407976 : Forces 13 101 15 [1,5,11,0,9,13,2,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407977 : Forces 13 101 15 [1,5,11,14,9,13,2,10,8,0,4,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407978 : Forces 13 101 15 [1,5,11,0,9,13,2,10,8,14,4,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step357169 : Forces 13 101 14 [1,5,11,0,9,13,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step407976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357170 : Forces 13 101 14 [1,5,11,0,9,0,2,10,8,13,4,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step267547 : Forces 13 101 13 [1,5,11,0,9,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step357167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357168⟩, True.intro⟩, step357169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179576 : Forces 13 101 12 [1,5,11,0,9,0,2,10,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267547
  decide +kernel

theorem step179577 : Forces 13 101 12 [1,5,0,11,9,0,2,10,8,0,4,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step179578 : Forces 13 101 12 [1,5,0,0,9,11,2,10,8,0,4,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step179579 : Forces 13 101 12 [1,5,0,0,9,0,2,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111870 : Forces 13 101 11 [1,5,0,0,9,0,2,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step179575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179576⟩, step179577⟩, True.intro⟩, step179578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111871 : Forces 13 101 11 [1,5,0,0,9,0,2,0,8,10,4,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59439 : Forces 13 101 10 [1,5,0,0,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step111866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111867⟩, step111868⟩, True.intro⟩, step111869⟩, True.intro⟩, step111870⟩, True.intro⟩, step111871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111872 : Forces 13 101 11 [1,5,0,0,0,9,2,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step267548 : Forces 13 101 13 [1,5,10,0,0,9,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step357171 : Forces 13 101 14 [1,5,10,12,0,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357172 : Forces 13 101 14 [1,5,10,12,13,9,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step357173 : Forces 13 101 14 [1,5,10,12,0,9,2,13,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step357174 : Forces 13 101 14 [1,5,10,12,0,9,2,0,8,13,4,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step267549 : Forces 13 101 13 [1,5,10,12,0,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357172⟩, True.intro⟩, True.intro⟩, step357173⟩, True.intro⟩, step357174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357175 : Forces 13 101 14 [1,5,10,0,12,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step357176 : Forces 13 101 14 [1,5,10,13,12,9,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step357177 : Forces 13 101 14 [1,5,10,0,12,9,2,13,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357178 : Forces 13 101 14 [1,5,10,0,12,9,2,0,8,13,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step267550 : Forces 13 101 13 [1,5,10,0,12,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357177⟩, True.intro⟩, step357178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267551 : Forces 13 101 13 [1,5,10,0,0,9,2,12,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x192d491e58841842082102),(1,p 0x64a5247962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step267552 : Forces 13 101 13 [1,5,10,0,0,9,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179580 : Forces 13 101 12 [1,5,10,0,0,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267549⟩, step267550⟩, True.intro⟩, True.intro⟩, step267551⟩, True.intro⟩, step267552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111873 : Forces 13 101 11 [1,5,10,0,0,9,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179580
  decide +kernel

theorem step267553 : Forces 13 101 13 [1,5,0,10,0,9,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step357179 : Forces 13 101 14 [1,5,12,10,0,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357180 : Forces 13 101 14 [1,5,12,10,13,9,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step407979 : Forces 13 101 15 [1,5,12,10,0,9,2,13,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407980 : Forces 13 101 15 [1,5,12,10,14,9,2,13,8,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step407981 : Forces 13 101 15 [1,5,12,10,0,9,2,13,8,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step357181 : Forces 13 101 14 [1,5,12,10,0,9,2,13,8,0,4,3] [] Required := by
  refine splitGap ?_ step407979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357182 : Forces 13 101 14 [1,5,12,10,0,9,2,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267554 : Forces 13 101 13 [1,5,12,10,0,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357180⟩, True.intro⟩, True.intro⟩, step357181⟩, True.intro⟩, step357182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357183 : Forces 13 101 14 [1,5,0,10,12,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357184 : Forces 13 101 14 [1,5,13,10,12,9,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step357185 : Forces 13 101 14 [1,5,0,10,12,9,2,13,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357186 : Forces 13 101 14 [1,5,0,10,12,9,2,0,8,13,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step267555 : Forces 13 101 13 [1,5,0,10,12,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357185⟩, True.intro⟩, step357186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357187 : Forces 13 101 14 [1,5,0,10,0,9,2,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357188 : Forces 13 101 14 [1,5,13,10,0,9,2,12,8,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357189 : Forces 13 101 14 [1,5,0,10,13,9,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step357190 : Forces 13 101 14 [1,5,0,10,0,9,2,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step267556 : Forces 13 101 13 [1,5,0,10,0,9,2,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step357187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357188⟩, True.intro⟩, step357189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357191 : Forces 13 101 14 [1,5,0,10,0,9,2,0,8,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357192 : Forces 13 101 14 [1,5,13,10,0,9,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step357193 : Forces 13 101 14 [1,5,0,10,13,9,2,0,8,12,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step357194 : Forces 13 101 14 [1,5,0,10,0,9,2,13,8,12,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step267557 : Forces 13 101 13 [1,5,0,10,0,9,2,0,8,12,4,3] [] Required := by
  refine splitGap ?_ step357191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357192⟩, True.intro⟩, step357193⟩, True.intro⟩, True.intro⟩, step357194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179581 : Forces 13 101 12 [1,5,0,10,0,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267554⟩, True.intro⟩, step267555⟩, True.intro⟩, True.intro⟩, step267556⟩, True.intro⟩, step267557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111874 : Forces 13 101 11 [1,5,0,10,0,9,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179581
  decide +kernel

theorem step267558 : Forces 13 101 13 [1,5,0,0,10,9,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step357195 : Forces 13 101 14 [1,5,12,0,10,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407982 : Forces 13 101 15 [1,5,12,13,10,9,2,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407983 : Forces 13 101 15 [1,5,12,13,10,9,2,14,8,0,4,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407984 : Forces 13 101 15 [1,5,12,13,10,9,2,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step357196 : Forces 13 101 14 [1,5,12,13,10,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407983⟩, True.intro⟩, step407984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357197 : Forces 13 101 14 [1,5,12,0,10,9,2,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step357198 : Forces 13 101 14 [1,5,12,0,10,9,2,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267559 : Forces 13 101 13 [1,5,12,0,10,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357197⟩, True.intro⟩, step357198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357199 : Forces 13 101 14 [1,5,0,12,10,9,2,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357200 : Forces 13 101 14 [1,5,13,12,10,9,2,0,8,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357201 : Forces 13 101 14 [1,5,0,12,10,9,2,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step357202 : Forces 13 101 14 [1,5,0,12,10,9,2,0,8,13,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step267560 : Forces 13 101 13 [1,5,0,12,10,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step357199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357201⟩, True.intro⟩, step357202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357203 : Forces 13 101 14 [1,5,0,0,10,9,2,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step357204 : Forces 13 101 14 [1,5,13,0,10,9,2,12,8,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357205 : Forces 13 101 14 [1,5,0,13,10,9,2,12,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step357206 : Forces 13 101 14 [1,5,0,0,10,9,2,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step267561 : Forces 13 101 13 [1,5,0,0,10,9,2,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step357203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357204⟩, step357205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267562 : Forces 13 101 13 [1,5,0,0,10,9,2,0,8,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179582 : Forces 13 101 12 [1,5,0,0,10,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267559⟩, step267560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267561⟩, True.intro⟩, step267562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111875 : Forces 13 101 11 [1,5,0,0,10,9,2,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179582
  decide +kernel

theorem step111876 : Forces 13 101 11 [1,5,0,0,0,9,2,10,8,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0xc98a48a520528e44f24418820c2),(385,p 0x325a923cb24418820c2),(384,p 0x325a923cb24318818c2),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step111877 : Forces 13 101 11 [1,5,0,0,0,9,2,0,8,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x4c941c420c3cb24318818c2),(1,p 0x59218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step59440 : Forces 13 101 10 [1,5,0,0,0,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step111872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111873⟩, step111874⟩, step111875⟩, True.intro⟩, True.intro⟩, step111876⟩, True.intro⟩, step111877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111878 : Forces 13 101 11 [1,5,0,0,0,0,2,9,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step111879 : Forces 13 101 11 [1,5,10,0,0,0,2,9,8,0,4,3] [] Required := by
  refine priced 10004 [(667,p 0x19314918a40c51c9a278a41852082902),(2000,p 0xa5287962108),(1333,p 0x162108)] ?_
  decide +kernel

theorem step267563 : Forces 13 101 13 [1,5,0,10,0,0,2,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step267564 : Forces 13 101 13 [1,5,12,10,0,0,2,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step357207 : Forces 13 101 14 [1,5,0,10,12,0,2,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step357208 : Forces 13 101 14 [1,5,13,10,12,0,2,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step407985 : Forces 13 101 15 [1,5,0,10,12,13,2,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407986 : Forces 13 101 15 [1,5,14,10,12,13,2,9,8,0,4,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step407987 : Forces 13 101 15 [1,5,0,10,12,13,2,9,8,14,4,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step357209 : Forces 13 101 14 [1,5,0,10,12,13,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step407985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357210 : Forces 13 101 14 [1,5,0,10,12,0,2,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267565 : Forces 13 101 13 [1,5,0,10,12,0,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step357207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357208⟩, True.intro⟩, True.intro⟩, step357209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357211 : Forces 13 101 14 [1,5,0,10,0,12,2,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357212 : Forces 13 101 14 [1,5,13,10,0,12,2,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step357213 : Forces 13 101 14 [1,5,0,10,13,12,2,9,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step357214 : Forces 13 101 14 [1,5,0,10,0,12,2,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267566 : Forces 13 101 13 [1,5,0,10,0,12,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step357211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357212⟩, True.intro⟩, step357213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267567 : Forces 13 101 13 [1,5,0,10,0,0,2,9,8,12,4,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step179583 : Forces 13 101 12 [1,5,0,10,0,0,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step267563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267564⟩, True.intro⟩, step267565⟩, step267566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111880 : Forces 13 101 11 [1,5,0,10,0,0,2,9,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179583
  decide +kernel

theorem step267568 : Forces 13 101 13 [1,5,0,0,10,0,2,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step267569 : Forces 13 101 13 [1,5,12,0,10,0,2,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step357215 : Forces 13 101 14 [1,5,0,12,10,0,2,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step357216 : Forces 13 101 14 [1,5,13,12,10,0,2,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step357217 : Forces 13 101 14 [1,5,0,12,10,13,2,9,8,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e2c518828c2),(2500,p 0x18c6)] ?_
  decide +kernel

theorem step357218 : Forces 13 101 14 [1,5,0,12,10,0,2,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267570 : Forces 13 101 13 [1,5,0,12,10,0,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step357215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357216⟩, True.intro⟩, True.intro⟩, step357217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267571 : Forces 13 101 13 [1,5,0,0,10,12,2,9,8,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f2c518828c2),(1667,p 0x1218c6)] ?_
  decide +kernel

theorem step267572 : Forces 13 101 13 [1,5,0,0,10,0,2,9,8,12,4,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step179584 : Forces 13 101 12 [1,5,0,0,10,0,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step267568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267569⟩, step267570⟩, True.intro⟩, step267571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111881 : Forces 13 101 11 [1,5,0,0,10,0,2,9,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179584
  decide +kernel

theorem step111882 : Forces 13 101 11 [1,5,0,0,0,10,2,9,8,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0xc98a48a520528e44f24418820c2),(385,p 0x325a923cb24418820c2),(384,p 0x325a923cb24318818c2),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step111883 : Forces 13 101 11 [1,5,0,0,0,0,2,9,8,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step59441 : Forces 13 101 10 [1,5,0,0,0,0,2,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step111878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111879⟩, step111880⟩, step111881⟩, step111882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59442 : Forces 13 101 10 [1,5,0,0,0,0,2,0,8,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step27571 : Forces 13 101 9 [1,5,0,0,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step59436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59437⟩, step59438⟩, step59439⟩, step59440⟩, True.intro⟩, step59441⟩, True.intro⟩, step59442⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
