import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81046 : Forces 13 101 10 [1,7,0,0,0,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step141673 : Forces 13 101 11 [1,7,9,0,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step219483 : Forces 13 101 12 [1,7,9,10,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step312582 : Forces 13 101 13 [1,7,9,10,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312583 : Forces 13 101 13 [1,7,9,10,11,12,3,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step312584 : Forces 13 101 13 [1,7,9,10,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312585 : Forces 13 101 13 [1,7,9,10,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219484 : Forces 13 101 12 [1,7,9,10,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312583⟩, True.intro⟩, step312584⟩, True.intro⟩, step312585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312586 : Forces 13 101 13 [1,7,9,10,0,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312587 : Forces 13 101 13 [1,7,9,10,12,11,3,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step312588 : Forces 13 101 13 [1,7,9,10,0,11,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312589 : Forces 13 101 13 [1,7,9,10,0,11,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219485 : Forces 13 101 12 [1,7,9,10,0,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312587⟩, True.intro⟩, True.intro⟩, step312588⟩, True.intro⟩, step312589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219486 : Forces 13 101 12 [1,7,9,10,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219487 : Forces 13 101 12 [1,7,9,10,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141674 : Forces 13 101 11 [1,7,9,10,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219484⟩, step219485⟩, True.intro⟩, step219486⟩, True.intro⟩, step219487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219488 : Forces 13 101 12 [1,7,9,0,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312590 : Forces 13 101 13 [1,7,9,11,10,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step383471 : Forces 13 101 14 [1,7,9,11,10,12,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step383472 : Forces 13 101 14 [1,7,9,11,10,12,3,13,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step383473 : Forces 13 101 14 [1,7,9,11,10,12,3,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312591 : Forces 13 101 13 [1,7,9,11,10,12,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383472⟩, True.intro⟩, step383473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312592 : Forces 13 101 13 [1,7,9,11,10,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312593 : Forces 13 101 13 [1,7,9,11,10,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219489 : Forces 13 101 12 [1,7,9,11,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312591⟩, True.intro⟩, step312592⟩, True.intro⟩, step312593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312594 : Forces 13 101 13 [1,7,9,0,10,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312595 : Forces 13 101 13 [1,7,9,12,10,11,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step312596 : Forces 13 101 13 [1,7,9,0,10,11,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312597 : Forces 13 101 13 [1,7,9,0,10,11,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219490 : Forces 13 101 12 [1,7,9,0,10,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312596⟩, True.intro⟩, step312597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219491 : Forces 13 101 12 [1,7,9,0,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219492 : Forces 13 101 12 [1,7,9,0,10,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141675 : Forces 13 101 11 [1,7,9,0,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219489⟩, True.intro⟩, step219490⟩, True.intro⟩, step219491⟩, True.intro⟩, step219492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219493 : Forces 13 101 12 [1,7,9,0,0,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312598 : Forces 13 101 13 [1,7,9,11,0,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421752 : Forces 13 101 15 [1,7,9,11,12,10,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421753 : Forces 13 101 15 [1,7,9,11,12,10,3,14,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step421754 : Forces 13 101 15 [1,7,9,11,12,10,3,0,5,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step383474 : Forces 13 101 14 [1,7,9,11,12,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421753⟩, True.intro⟩, step421754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312599 : Forces 13 101 13 [1,7,9,11,12,10,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383474
  decide +kernel

theorem step312600 : Forces 13 101 13 [1,7,9,11,0,10,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312601 : Forces 13 101 13 [1,7,9,11,0,10,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219494 : Forces 13 101 12 [1,7,9,11,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312599⟩, True.intro⟩, True.intro⟩, step312600⟩, True.intro⟩, step312601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312602 : Forces 13 101 13 [1,7,9,0,11,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312603 : Forces 13 101 13 [1,7,9,12,11,10,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step312604 : Forces 13 101 13 [1,7,9,0,11,10,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312605 : Forces 13 101 13 [1,7,9,0,11,10,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219495 : Forces 13 101 12 [1,7,9,0,11,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312604⟩, True.intro⟩, step312605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219496 : Forces 13 101 12 [1,7,9,0,0,10,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219497 : Forces 13 101 12 [1,7,9,0,0,10,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141676 : Forces 13 101 11 [1,7,9,0,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219494⟩, step219495⟩, True.intro⟩, True.intro⟩, step219496⟩, True.intro⟩, step219497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219498 : Forces 13 101 12 [1,7,9,0,0,0,3,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step312606 : Forces 13 101 13 [1,7,9,11,0,0,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step421755 : Forces 13 101 15 [1,7,9,11,12,0,3,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421756 : Forces 13 101 15 [1,7,9,11,12,14,3,10,5,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step421757 : Forces 13 101 15 [1,7,9,11,12,0,3,10,5,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step383475 : Forces 13 101 14 [1,7,9,11,12,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step421755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312607 : Forces 13 101 13 [1,7,9,11,12,0,3,10,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383475
  decide +kernel

theorem step312608 : Forces 13 101 13 [1,7,9,11,0,12,3,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step312609 : Forces 13 101 13 [1,7,9,11,0,0,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219499 : Forces 13 101 12 [1,7,9,11,0,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312607⟩, step312608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312610 : Forces 13 101 13 [1,7,9,0,11,0,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421758 : Forces 13 101 15 [1,7,9,12,11,0,3,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421759 : Forces 13 101 15 [1,7,9,12,11,14,3,10,5,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step421760 : Forces 13 101 15 [1,7,9,12,11,0,3,10,5,14,4,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step383476 : Forces 13 101 14 [1,7,9,12,11,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step421758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312611 : Forces 13 101 13 [1,7,9,12,11,0,3,10,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383476
  decide +kernel

theorem step312612 : Forces 13 101 13 [1,7,9,0,11,12,3,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step312613 : Forces 13 101 13 [1,7,9,0,11,0,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219500 : Forces 13 101 12 [1,7,9,0,11,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312611⟩, True.intro⟩, step312612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219501 : Forces 13 101 12 [1,7,9,0,0,11,3,10,5,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step219502 : Forces 13 101 12 [1,7,9,0,0,0,3,10,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141677 : Forces 13 101 11 [1,7,9,0,0,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step219498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219499⟩, step219500⟩, step219501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141678 : Forces 13 101 11 [1,7,9,0,0,0,3,0,5,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step81047 : Forces 13 101 10 [1,7,9,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141674⟩, step141675⟩, step141676⟩, True.intro⟩, step141677⟩, True.intro⟩, step141678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141679 : Forces 13 101 11 [1,7,0,9,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219503 : Forces 13 101 12 [1,7,10,9,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step312614 : Forces 13 101 13 [1,7,10,9,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312615 : Forces 13 101 13 [1,7,10,9,11,12,3,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step312616 : Forces 13 101 13 [1,7,10,9,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312617 : Forces 13 101 13 [1,7,10,9,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219504 : Forces 13 101 12 [1,7,10,9,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312615⟩, True.intro⟩, step312616⟩, True.intro⟩, step312617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312618 : Forces 13 101 13 [1,7,10,9,0,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312619 : Forces 13 101 13 [1,7,10,9,12,11,3,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step312620 : Forces 13 101 13 [1,7,10,9,0,11,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312621 : Forces 13 101 13 [1,7,10,9,0,11,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219505 : Forces 13 101 12 [1,7,10,9,0,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312619⟩, True.intro⟩, True.intro⟩, step312620⟩, True.intro⟩, step312621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219506 : Forces 13 101 12 [1,7,10,9,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step219507 : Forces 13 101 12 [1,7,10,9,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141680 : Forces 13 101 11 [1,7,10,9,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219504⟩, step219505⟩, True.intro⟩, step219506⟩, True.intro⟩, step219507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219508 : Forces 13 101 12 [1,7,0,9,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219509 : Forces 13 101 12 [1,7,11,9,10,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step312622 : Forces 13 101 13 [1,7,0,9,10,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312623 : Forces 13 101 13 [1,7,12,9,10,11,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step383477 : Forces 13 101 14 [1,7,0,9,10,11,3,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step383478 : Forces 13 101 14 [1,7,13,9,10,11,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step383479 : Forces 13 101 14 [1,7,0,9,10,11,3,12,5,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step312624 : Forces 13 101 13 [1,7,0,9,10,11,3,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step383477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312625 : Forces 13 101 13 [1,7,0,9,10,11,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step219510 : Forces 13 101 12 [1,7,0,9,10,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312624⟩, True.intro⟩, step312625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219511 : Forces 13 101 12 [1,7,0,9,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step219512 : Forces 13 101 12 [1,7,0,9,10,0,3,0,5,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step141681 : Forces 13 101 11 [1,7,0,9,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219509⟩, True.intro⟩, True.intro⟩, step219510⟩, True.intro⟩, step219511⟩, True.intro⟩, step219512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219513 : Forces 13 101 12 [1,7,0,9,0,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step312626 : Forces 13 101 13 [1,7,11,9,0,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421761 : Forces 13 101 15 [1,7,11,9,12,10,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421762 : Forces 13 101 15 [1,7,11,9,12,10,3,14,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421763 : Forces 13 101 15 [1,7,11,9,12,10,3,0,5,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step383480 : Forces 13 101 14 [1,7,11,9,12,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421762⟩, True.intro⟩, step421763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312627 : Forces 13 101 13 [1,7,11,9,12,10,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383480
  decide +kernel

theorem step312628 : Forces 13 101 13 [1,7,11,9,0,10,3,12,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step312629 : Forces 13 101 13 [1,7,11,9,0,10,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219514 : Forces 13 101 12 [1,7,11,9,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312627⟩, True.intro⟩, True.intro⟩, step312628⟩, True.intro⟩, step312629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312630 : Forces 13 101 13 [1,7,0,9,11,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312631 : Forces 13 101 13 [1,7,12,9,11,10,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step312632 : Forces 13 101 13 [1,7,0,9,11,10,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step312633 : Forces 13 101 13 [1,7,0,9,11,10,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step219515 : Forces 13 101 12 [1,7,0,9,11,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312632⟩, True.intro⟩, step312633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312634 : Forces 13 101 13 [1,7,0,9,0,10,3,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312635 : Forces 13 101 13 [1,7,12,9,0,10,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step312636 : Forces 13 101 13 [1,7,0,9,12,10,3,11,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c3c518828c2),(1539,p 0x18c6)] ?_
  decide +kernel

theorem step312637 : Forces 13 101 13 [1,7,0,9,0,10,3,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step219516 : Forces 13 101 12 [1,7,0,9,0,10,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step312634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312635⟩, True.intro⟩, step312636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219517 : Forces 13 101 12 [1,7,0,9,0,10,3,0,5,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step141682 : Forces 13 101 11 [1,7,0,9,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219514⟩, True.intro⟩, step219515⟩, True.intro⟩, True.intro⟩, step219516⟩, True.intro⟩, step219517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219518 : Forces 13 101 12 [1,7,0,9,0,0,3,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step219519 : Forces 13 101 12 [1,7,11,9,0,0,3,10,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step312638 : Forces 13 101 13 [1,7,0,9,11,0,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312639 : Forces 13 101 13 [1,7,12,9,11,0,3,10,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step312640 : Forces 13 101 13 [1,7,0,9,11,12,3,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step312641 : Forces 13 101 13 [1,7,0,9,11,0,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219520 : Forces 13 101 12 [1,7,0,9,11,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312639⟩, True.intro⟩, True.intro⟩, step312640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312642 : Forces 13 101 13 [1,7,0,9,0,11,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312643 : Forces 13 101 13 [1,7,12,9,0,11,3,10,5,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step312644 : Forces 13 101 13 [1,7,0,9,12,11,3,10,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c3c518828c2),(1539,p 0x18c6)] ?_
  decide +kernel

theorem step312645 : Forces 13 101 13 [1,7,0,9,0,11,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219521 : Forces 13 101 12 [1,7,0,9,0,11,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312643⟩, True.intro⟩, step312644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219522 : Forces 13 101 12 [1,7,0,9,0,0,3,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step141683 : Forces 13 101 11 [1,7,0,9,0,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step219518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219519⟩, True.intro⟩, step219520⟩, step219521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141684 : Forces 13 101 11 [1,7,0,9,0,0,3,0,5,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step81048 : Forces 13 101 10 [1,7,0,9,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141680⟩, True.intro⟩, step141681⟩, step141682⟩, True.intro⟩, step141683⟩, True.intro⟩, step141684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141685 : Forces 13 101 11 [1,7,0,0,9,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219523 : Forces 13 101 12 [1,7,10,0,9,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312646 : Forces 13 101 13 [1,7,10,11,9,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312647 : Forces 13 101 13 [1,7,10,11,9,12,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step312648 : Forces 13 101 13 [1,7,10,11,9,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312649 : Forces 13 101 13 [1,7,10,11,9,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219524 : Forces 13 101 12 [1,7,10,11,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312647⟩, True.intro⟩, step312648⟩, True.intro⟩, step312649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312650 : Forces 13 101 13 [1,7,10,0,9,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383481 : Forces 13 101 14 [1,7,10,12,9,11,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step383482 : Forces 13 101 14 [1,7,10,12,9,11,3,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step383483 : Forces 13 101 14 [1,7,10,12,9,11,3,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312651 : Forces 13 101 13 [1,7,10,12,9,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383482⟩, True.intro⟩, step383483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312652 : Forces 13 101 13 [1,7,10,0,9,11,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312653 : Forces 13 101 13 [1,7,10,0,9,11,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219525 : Forces 13 101 12 [1,7,10,0,9,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312652⟩, True.intro⟩, step312653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312654 : Forces 13 101 13 [1,7,10,0,9,0,3,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step383484 : Forces 13 101 14 [1,7,10,12,9,0,3,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step383485 : Forces 13 101 14 [1,7,10,12,9,13,3,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step383486 : Forces 13 101 14 [1,7,10,12,9,0,3,11,5,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step312655 : Forces 13 101 13 [1,7,10,12,9,0,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step383484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383487 : Forces 13 101 14 [1,7,10,0,9,12,3,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step383488 : Forces 13 101 14 [1,7,10,13,9,12,3,11,5,0,4,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step383489 : Forces 13 101 14 [1,7,10,0,9,12,3,11,5,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step312656 : Forces 13 101 13 [1,7,10,0,9,12,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step383487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312657 : Forces 13 101 13 [1,7,10,0,9,0,3,11,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219526 : Forces 13 101 12 [1,7,10,0,9,0,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step312654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312655⟩, True.intro⟩, step312656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219527 : Forces 13 101 12 [1,7,10,0,9,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141686 : Forces 13 101 11 [1,7,10,0,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219524⟩, True.intro⟩, step219525⟩, True.intro⟩, step219526⟩, True.intro⟩, step219527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219528 : Forces 13 101 12 [1,7,0,10,9,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219529 : Forces 13 101 12 [1,7,11,10,9,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step312658 : Forces 13 101 13 [1,7,0,10,9,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312659 : Forces 13 101 13 [1,7,12,10,9,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step312660 : Forces 13 101 13 [1,7,0,10,9,11,3,12,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step312661 : Forces 13 101 13 [1,7,0,10,9,11,3,0,5,12,4,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step219530 : Forces 13 101 12 [1,7,0,10,9,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312660⟩, True.intro⟩, step312661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219531 : Forces 13 101 12 [1,7,0,10,9,0,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step219532 : Forces 13 101 12 [1,7,0,10,9,0,3,0,5,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step141687 : Forces 13 101 11 [1,7,0,10,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219529⟩, True.intro⟩, True.intro⟩, step219530⟩, True.intro⟩, step219531⟩, True.intro⟩, step219532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219533 : Forces 13 101 12 [1,7,0,0,9,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step219534 : Forces 13 101 12 [1,7,11,0,9,10,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step312662 : Forces 13 101 13 [1,7,0,11,9,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312663 : Forces 13 101 13 [1,7,12,11,9,10,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step312664 : Forces 13 101 13 [1,7,0,11,9,10,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step312665 : Forces 13 101 13 [1,7,0,11,9,10,3,0,5,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a0e24318818c2)] ?_
  decide +kernel

theorem step219535 : Forces 13 101 12 [1,7,0,11,9,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312664⟩, True.intro⟩, step312665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219536 : Forces 13 101 12 [1,7,0,0,9,10,3,11,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step219537 : Forces 13 101 12 [1,7,0,0,9,10,3,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step141688 : Forces 13 101 11 [1,7,0,0,9,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219534⟩, step219535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219536⟩, True.intro⟩, step219537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219538 : Forces 13 101 12 [1,7,0,0,9,0,3,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step219539 : Forces 13 101 12 [1,7,11,0,9,0,3,10,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step312666 : Forces 13 101 13 [1,7,0,11,9,0,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312667 : Forces 13 101 13 [1,7,12,11,9,0,3,10,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step312668 : Forces 13 101 13 [1,7,0,11,9,12,3,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step312669 : Forces 13 101 13 [1,7,0,11,9,0,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219540 : Forces 13 101 12 [1,7,0,11,9,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312667⟩, True.intro⟩, True.intro⟩, step312668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219541 : Forces 13 101 12 [1,7,0,0,9,11,3,10,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f2c518828c2),(1667,p 0x1218c6)] ?_
  decide +kernel

theorem step219542 : Forces 13 101 12 [1,7,0,0,9,0,3,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step141689 : Forces 13 101 11 [1,7,0,0,9,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step219538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219539⟩, step219540⟩, True.intro⟩, step219541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141690 : Forces 13 101 11 [1,7,0,0,9,0,3,0,5,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step81049 : Forces 13 101 10 [1,7,0,0,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141686⟩, step141687⟩, True.intro⟩, step141688⟩, True.intro⟩, step141689⟩, True.intro⟩, step141690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141691 : Forces 13 101 11 [1,7,0,0,0,9,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step219543 : Forces 13 101 12 [1,7,10,0,0,9,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step383490 : Forces 13 101 14 [1,7,10,11,0,9,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421764 : Forces 13 101 15 [1,7,10,11,13,9,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421765 : Forces 13 101 15 [1,7,10,11,13,9,3,14,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step421766 : Forces 13 101 15 [1,7,10,11,13,9,3,0,5,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383491 : Forces 13 101 14 [1,7,10,11,13,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421765⟩, True.intro⟩, step421766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383492 : Forces 13 101 14 [1,7,10,11,0,9,3,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step383493 : Forces 13 101 14 [1,7,10,11,0,9,3,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312670 : Forces 13 101 13 [1,7,10,11,0,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383491⟩, True.intro⟩, True.intro⟩, step383492⟩, True.intro⟩, step383493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219544 : Forces 13 101 12 [1,7,10,11,0,9,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312670
  decide +kernel

theorem step383494 : Forces 13 101 14 [1,7,10,0,11,9,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383495 : Forces 13 101 14 [1,7,10,13,11,9,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383496 : Forces 13 101 14 [1,7,10,0,11,9,3,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step383497 : Forces 13 101 14 [1,7,10,0,11,9,3,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312671 : Forces 13 101 13 [1,7,10,0,11,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383496⟩, True.intro⟩, step383497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219545 : Forces 13 101 12 [1,7,10,0,11,9,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312671
  decide +kernel

theorem step383498 : Forces 13 101 14 [1,7,10,0,0,9,3,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step383499 : Forces 13 101 14 [1,7,10,13,0,9,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step440050 : Forces 13 101 16 [1,7,10,0,13,9,3,11,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440051 : Forces 13 101 16 [1,7,10,15,13,9,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 5 9 28 ?_
  decide +kernel

theorem step440052 : Forces 13 101 16 [1,7,10,0,13,9,3,11,5,15,4,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step421767 : Forces 13 101 15 [1,7,10,0,13,9,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step440050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383500 : Forces 13 101 14 [1,7,10,0,13,9,3,11,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step421767
  decide +kernel

theorem step383501 : Forces 13 101 14 [1,7,10,0,0,9,3,11,5,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step312672 : Forces 13 101 13 [1,7,10,0,0,9,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step383498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383499⟩, step383500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219546 : Forces 13 101 12 [1,7,10,0,0,9,3,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312672
  decide +kernel

theorem step219547 : Forces 13 101 12 [1,7,10,0,0,9,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141692 : Forces 13 101 11 [1,7,10,0,0,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219544⟩, step219545⟩, True.intro⟩, True.intro⟩, step219546⟩, True.intro⟩, step219547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219548 : Forces 13 101 12 [1,7,0,10,0,9,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step383502 : Forces 13 101 14 [1,7,11,10,0,9,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421768 : Forces 13 101 15 [1,7,11,10,13,9,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421769 : Forces 13 101 15 [1,7,11,10,13,9,3,14,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421770 : Forces 13 101 15 [1,7,11,10,13,9,3,0,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step383503 : Forces 13 101 14 [1,7,11,10,13,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421769⟩, True.intro⟩, step421770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383504 : Forces 13 101 14 [1,7,11,10,0,9,3,13,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step383505 : Forces 13 101 14 [1,7,11,10,0,9,3,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312673 : Forces 13 101 13 [1,7,11,10,0,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383503⟩, True.intro⟩, True.intro⟩, step383504⟩, True.intro⟩, step383505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219549 : Forces 13 101 12 [1,7,11,10,0,9,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312673
  decide +kernel

theorem step383506 : Forces 13 101 14 [1,7,0,10,11,9,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383507 : Forces 13 101 14 [1,7,13,10,11,9,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383508 : Forces 13 101 14 [1,7,0,10,11,9,3,13,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step421771 : Forces 13 101 15 [1,7,0,10,11,9,3,0,5,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421772 : Forces 13 101 15 [1,7,14,10,11,9,3,0,5,13,4,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step421773 : Forces 13 101 15 [1,7,0,10,11,9,3,14,5,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step383509 : Forces 13 101 14 [1,7,0,10,11,9,3,0,5,13,4,2] [] Required := by
  refine splitGap ?_ step421771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312674 : Forces 13 101 13 [1,7,0,10,11,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383508⟩, True.intro⟩, step383509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219550 : Forces 13 101 12 [1,7,0,10,11,9,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312674
  decide +kernel

theorem step383510 : Forces 13 101 14 [1,7,0,10,0,9,3,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383511 : Forces 13 101 14 [1,7,13,10,0,9,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383512 : Forces 13 101 14 [1,7,0,10,13,9,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step383513 : Forces 13 101 14 [1,7,0,10,0,9,3,11,5,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step312675 : Forces 13 101 13 [1,7,0,10,0,9,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step383510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383511⟩, True.intro⟩, step383512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219551 : Forces 13 101 12 [1,7,0,10,0,9,3,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312675
  decide +kernel

theorem step219552 : Forces 13 101 12 [1,7,0,10,0,9,3,0,5,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e294824318818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step141693 : Forces 13 101 11 [1,7,0,10,0,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219549⟩, True.intro⟩, step219550⟩, True.intro⟩, True.intro⟩, step219551⟩, True.intro⟩, step219552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219553 : Forces 13 101 12 [1,7,0,0,10,9,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step219554 : Forces 13 101 12 [1,7,11,0,10,9,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step383514 : Forces 13 101 14 [1,7,0,11,10,9,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383515 : Forces 13 101 14 [1,7,13,11,10,9,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step383516 : Forces 13 101 14 [1,7,0,11,10,9,3,13,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step383517 : Forces 13 101 14 [1,7,0,11,10,9,3,0,5,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312676 : Forces 13 101 13 [1,7,0,11,10,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383516⟩, True.intro⟩, step383517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219555 : Forces 13 101 12 [1,7,0,11,10,9,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312676
  decide +kernel

theorem step219556 : Forces 13 101 12 [1,7,0,0,10,9,3,11,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step219557 : Forces 13 101 12 [1,7,0,0,10,9,3,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step141694 : Forces 13 101 11 [1,7,0,0,10,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219554⟩, step219555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219556⟩, True.intro⟩, step219557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141695 : Forces 13 101 11 [1,7,0,0,0,9,3,10,5,0,4,2] [] Required := by
  refine priced 10001 [(357,p 0xc98a48c5205a8e4cf2c418820c2),(714,p 0x3262923cd24418820c2),(358,p 0x325a923cb24318818c2),(1785,p 0x59218c6)] ?_
  decide +kernel

theorem step141696 : Forces 13 101 11 [1,7,0,0,0,9,3,0,5,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step81050 : Forces 13 101 10 [1,7,0,0,0,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141692⟩, step141693⟩, step141694⟩, True.intro⟩, True.intro⟩, step141695⟩, True.intro⟩, step141696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141697 : Forces 13 101 11 [1,7,0,0,0,0,3,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step141698 : Forces 13 101 11 [1,7,10,0,0,0,3,9,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step219558 : Forces 13 101 12 [1,7,0,10,0,0,3,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step383518 : Forces 13 101 14 [1,7,11,10,0,0,3,9,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step383519 : Forces 13 101 14 [1,7,11,10,13,0,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c93143988),(1667,p 0x318c)] ?_
  decide +kernel

theorem step440053 : Forces 13 101 16 [1,7,11,10,0,13,3,9,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440054 : Forces 13 101 16 [1,7,11,10,15,13,3,9,5,0,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step440055 : Forces 13 101 16 [1,7,11,10,0,13,3,9,5,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step421774 : Forces 13 101 15 [1,7,11,10,0,13,3,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step440053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383520 : Forces 13 101 14 [1,7,11,10,0,13,3,9,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step421774
  decide +kernel

theorem step383521 : Forces 13 101 14 [1,7,11,10,0,0,3,9,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312677 : Forces 13 101 13 [1,7,11,10,0,0,3,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step383518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383519⟩, step383520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219559 : Forces 13 101 12 [1,7,11,10,0,0,3,9,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312677
  decide +kernel

theorem step219560 : Forces 13 101 12 [1,7,0,10,11,0,3,9,5,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step219561 : Forces 13 101 12 [1,7,0,10,0,11,3,9,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step219562 : Forces 13 101 12 [1,7,0,10,0,0,3,9,5,11,4,2] [] Required := by
  refine collision 6 9 9 12 17 ?_
  decide +kernel

theorem step141699 : Forces 13 101 11 [1,7,0,10,0,0,3,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step219558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219559⟩, True.intro⟩, step219560⟩, step219561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141700 : Forces 13 101 11 [1,7,0,0,10,0,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f2c518828c2),(1667,p 0x18c61218c6)] ?_
  decide +kernel

theorem step141701 : Forces 13 101 11 [1,7,0,0,0,10,3,9,5,0,4,2] [] Required := by
  refine priced 10001 [(357,p 0xc98a48c5205a8e4cf2c418820c2),(714,p 0x3262923cd24418820c2),(358,p 0x325a923cb24318818c2),(1785,p 0x59218c6)] ?_
  decide +kernel

theorem step141702 : Forces 13 101 11 [1,7,0,0,0,0,3,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step81051 : Forces 13 101 10 [1,7,0,0,0,0,3,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step141697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141698⟩, step141699⟩, step141700⟩, step141701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81052 : Forces 13 101 10 [1,7,0,0,0,0,3,0,5,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step38665 : Forces 13 101 9 [1,7,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81047⟩, step81048⟩, step81049⟩, step81050⟩, True.intro⟩, step81051⟩, True.intro⟩, step81052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17387 : Forces 13 101 8 [1,7,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step38665
  decide +kernel

end Pure13L101
