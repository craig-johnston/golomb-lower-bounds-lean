import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84345 : Forces 13 101 10 [1,7,0,0,0,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step145375 : Forces 13 101 11 [1,7,9,0,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step224244 : Forces 13 101 12 [1,7,9,10,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step317659 : Forces 13 101 13 [1,7,9,10,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317660 : Forces 13 101 13 [1,7,9,10,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317661 : Forces 13 101 13 [1,7,9,10,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step317662 : Forces 13 101 13 [1,7,9,10,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224245 : Forces 13 101 12 [1,7,9,10,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317660⟩, True.intro⟩, step317661⟩, True.intro⟩, step317662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224246 : Forces 13 101 12 [1,7,9,10,0,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224247 : Forces 13 101 12 [1,7,9,10,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step224248 : Forces 13 101 12 [1,7,9,10,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145376 : Forces 13 101 11 [1,7,9,10,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224245⟩, step224246⟩, True.intro⟩, step224247⟩, True.intro⟩, step224248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224249 : Forces 13 101 12 [1,7,9,0,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317663 : Forces 13 101 13 [1,7,9,11,10,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317664 : Forces 13 101 13 [1,7,9,11,10,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317665 : Forces 13 101 13 [1,7,9,11,10,0,5,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step317666 : Forces 13 101 13 [1,7,9,11,10,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224250 : Forces 13 101 12 [1,7,9,11,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317664⟩, True.intro⟩, step317665⟩, True.intro⟩, step317666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224251 : Forces 13 101 12 [1,7,9,0,10,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224252 : Forces 13 101 12 [1,7,9,0,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step224253 : Forces 13 101 12 [1,7,9,0,10,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145377 : Forces 13 101 11 [1,7,9,0,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224250⟩, True.intro⟩, step224251⟩, True.intro⟩, step224252⟩, True.intro⟩, step224253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224254 : Forces 13 101 12 [1,7,9,0,0,10,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317667 : Forces 13 101 13 [1,7,9,11,0,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317668 : Forces 13 101 13 [1,7,9,11,12,10,5,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step317669 : Forces 13 101 13 [1,7,9,11,0,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317670 : Forces 13 101 13 [1,7,9,11,0,10,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224255 : Forces 13 101 12 [1,7,9,11,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317668⟩, True.intro⟩, True.intro⟩, step317669⟩, True.intro⟩, step317670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317671 : Forces 13 101 13 [1,7,9,0,11,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317672 : Forces 13 101 13 [1,7,9,12,11,10,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step317673 : Forces 13 101 13 [1,7,9,0,11,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317674 : Forces 13 101 13 [1,7,9,0,11,10,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224256 : Forces 13 101 12 [1,7,9,0,11,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317673⟩, True.intro⟩, step317674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224257 : Forces 13 101 12 [1,7,9,0,0,10,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step224258 : Forces 13 101 12 [1,7,9,0,0,10,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145378 : Forces 13 101 11 [1,7,9,0,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224255⟩, step224256⟩, True.intro⟩, True.intro⟩, step224257⟩, True.intro⟩, step224258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224259 : Forces 13 101 12 [1,7,9,0,0,0,5,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step317675 : Forces 13 101 13 [1,7,9,11,0,0,5,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step423598 : Forces 13 101 15 [1,7,9,11,12,0,5,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423599 : Forces 13 101 15 [1,7,9,11,12,14,5,10,3,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step423600 : Forces 13 101 15 [1,7,9,11,12,0,5,10,3,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step386781 : Forces 13 101 14 [1,7,9,11,12,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317676 : Forces 13 101 13 [1,7,9,11,12,0,5,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386781
  decide +kernel

theorem step317677 : Forces 13 101 13 [1,7,9,11,0,12,5,10,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step317678 : Forces 13 101 13 [1,7,9,11,0,0,5,10,3,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step224260 : Forces 13 101 12 [1,7,9,11,0,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317676⟩, step317677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317679 : Forces 13 101 13 [1,7,9,0,11,0,5,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step423601 : Forces 13 101 15 [1,7,9,12,11,0,5,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423602 : Forces 13 101 15 [1,7,9,12,11,14,5,10,3,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step423603 : Forces 13 101 15 [1,7,9,12,11,0,5,10,3,14,4,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step386782 : Forces 13 101 14 [1,7,9,12,11,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317680 : Forces 13 101 13 [1,7,9,12,11,0,5,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386782
  decide +kernel

theorem step317681 : Forces 13 101 13 [1,7,9,0,11,12,5,10,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317682 : Forces 13 101 13 [1,7,9,0,11,0,5,10,3,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step224261 : Forces 13 101 12 [1,7,9,0,11,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317680⟩, True.intro⟩, step317681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224262 : Forces 13 101 12 [1,7,9,0,0,11,5,10,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224263 : Forces 13 101 12 [1,7,9,0,0,0,5,10,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145379 : Forces 13 101 11 [1,7,9,0,0,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224260⟩, step224261⟩, step224262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145380 : Forces 13 101 11 [1,7,9,0,0,0,5,0,3,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step84346 : Forces 13 101 10 [1,7,9,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145376⟩, step145377⟩, step145378⟩, True.intro⟩, step145379⟩, True.intro⟩, step145380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145381 : Forces 13 101 11 [1,7,0,9,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step224264 : Forces 13 101 12 [1,7,10,9,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step317683 : Forces 13 101 13 [1,7,10,9,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317684 : Forces 13 101 13 [1,7,10,9,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317685 : Forces 13 101 13 [1,7,10,9,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step317686 : Forces 13 101 13 [1,7,10,9,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224265 : Forces 13 101 12 [1,7,10,9,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317684⟩, True.intro⟩, step317685⟩, True.intro⟩, step317686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317687 : Forces 13 101 13 [1,7,10,9,0,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386783 : Forces 13 101 14 [1,7,10,9,12,11,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386784 : Forces 13 101 14 [1,7,10,9,12,11,5,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386785 : Forces 13 101 14 [1,7,10,9,12,11,5,0,3,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step317688 : Forces 13 101 13 [1,7,10,9,12,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386784⟩, True.intro⟩, step386785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317689 : Forces 13 101 13 [1,7,10,9,0,11,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step317690 : Forces 13 101 13 [1,7,10,9,0,11,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224266 : Forces 13 101 12 [1,7,10,9,0,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317688⟩, True.intro⟩, True.intro⟩, step317689⟩, True.intro⟩, step317690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224267 : Forces 13 101 12 [1,7,10,9,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step224268 : Forces 13 101 12 [1,7,10,9,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145382 : Forces 13 101 11 [1,7,10,9,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224265⟩, step224266⟩, True.intro⟩, step224267⟩, True.intro⟩, step224268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224269 : Forces 13 101 12 [1,7,0,9,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step224270 : Forces 13 101 12 [1,7,11,9,10,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317691 : Forces 13 101 13 [1,7,0,9,10,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317692 : Forces 13 101 13 [1,7,12,9,10,11,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step386786 : Forces 13 101 14 [1,7,0,9,10,11,5,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386787 : Forces 13 101 14 [1,7,13,9,10,11,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step386788 : Forces 13 101 14 [1,7,0,9,10,11,5,12,3,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step317693 : Forces 13 101 13 [1,7,0,9,10,11,5,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317694 : Forces 13 101 13 [1,7,0,9,10,11,5,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224271 : Forces 13 101 12 [1,7,0,9,10,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317693⟩, True.intro⟩, step317694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224272 : Forces 13 101 12 [1,7,0,9,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step224273 : Forces 13 101 12 [1,7,0,9,10,0,5,0,3,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step145383 : Forces 13 101 11 [1,7,0,9,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224270⟩, True.intro⟩, True.intro⟩, step224271⟩, True.intro⟩, step224272⟩, True.intro⟩, step224273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224274 : Forces 13 101 12 [1,7,0,9,0,10,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317695 : Forces 13 101 13 [1,7,11,9,0,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317696 : Forces 13 101 13 [1,7,11,9,12,10,5,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step317697 : Forces 13 101 13 [1,7,11,9,0,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317698 : Forces 13 101 13 [1,7,11,9,0,10,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224275 : Forces 13 101 12 [1,7,11,9,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317696⟩, True.intro⟩, True.intro⟩, step317697⟩, True.intro⟩, step317698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317699 : Forces 13 101 13 [1,7,0,9,11,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317700 : Forces 13 101 13 [1,7,12,9,11,10,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step317701 : Forces 13 101 13 [1,7,0,9,11,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317702 : Forces 13 101 13 [1,7,0,9,11,10,5,0,3,12,4,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step224276 : Forces 13 101 12 [1,7,0,9,11,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317701⟩, True.intro⟩, step317702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317703 : Forces 13 101 13 [1,7,0,9,0,10,5,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317704 : Forces 13 101 13 [1,7,12,9,0,10,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step386789 : Forces 13 101 14 [1,7,0,9,12,10,5,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386790 : Forces 13 101 14 [1,7,13,9,12,10,5,11,3,0,4,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step386791 : Forces 13 101 14 [1,7,0,9,12,10,5,11,3,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step317705 : Forces 13 101 13 [1,7,0,9,12,10,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317706 : Forces 13 101 13 [1,7,0,9,0,10,5,11,3,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step224277 : Forces 13 101 12 [1,7,0,9,0,10,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317704⟩, True.intro⟩, step317705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224278 : Forces 13 101 12 [1,7,0,9,0,10,5,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145384 : Forces 13 101 11 [1,7,0,9,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224275⟩, True.intro⟩, step224276⟩, True.intro⟩, True.intro⟩, step224277⟩, True.intro⟩, step224278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224279 : Forces 13 101 12 [1,7,0,9,0,0,5,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step224280 : Forces 13 101 12 [1,7,11,9,0,0,5,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step317707 : Forces 13 101 13 [1,7,0,9,11,0,5,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317708 : Forces 13 101 13 [1,7,12,9,11,0,5,10,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step317709 : Forces 13 101 13 [1,7,0,9,11,12,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e34518828c2),(294,p 0xc98a48c520628e2c518828c2),(294,p 0xc98a48c520528e2c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step317710 : Forces 13 101 13 [1,7,0,9,11,0,5,10,3,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step224281 : Forces 13 101 12 [1,7,0,9,11,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317708⟩, True.intro⟩, True.intro⟩, step317709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317711 : Forces 13 101 13 [1,7,0,9,0,11,5,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317712 : Forces 13 101 13 [1,7,12,9,0,11,5,10,3,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step317713 : Forces 13 101 13 [1,7,0,9,12,11,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step317714 : Forces 13 101 13 [1,7,0,9,0,11,5,10,3,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step224282 : Forces 13 101 12 [1,7,0,9,0,11,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317712⟩, True.intro⟩, step317713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224283 : Forces 13 101 12 [1,7,0,9,0,0,5,10,3,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step145385 : Forces 13 101 11 [1,7,0,9,0,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224280⟩, True.intro⟩, step224281⟩, step224282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145386 : Forces 13 101 11 [1,7,0,9,0,0,5,0,3,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step84347 : Forces 13 101 10 [1,7,0,9,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145382⟩, True.intro⟩, step145383⟩, step145384⟩, True.intro⟩, step145385⟩, True.intro⟩, step145386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145387 : Forces 13 101 11 [1,7,0,0,9,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step224284 : Forces 13 101 12 [1,7,10,0,9,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317715 : Forces 13 101 13 [1,7,10,11,9,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317716 : Forces 13 101 13 [1,7,10,11,9,12,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317717 : Forces 13 101 13 [1,7,10,11,9,0,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step317718 : Forces 13 101 13 [1,7,10,11,9,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224285 : Forces 13 101 12 [1,7,10,11,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317716⟩, True.intro⟩, step317717⟩, True.intro⟩, step317718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317719 : Forces 13 101 13 [1,7,10,0,9,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386792 : Forces 13 101 14 [1,7,10,12,9,11,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386793 : Forces 13 101 14 [1,7,10,12,9,11,5,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386794 : Forces 13 101 14 [1,7,10,12,9,11,5,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317720 : Forces 13 101 13 [1,7,10,12,9,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386793⟩, True.intro⟩, step386794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317721 : Forces 13 101 13 [1,7,10,0,9,11,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step317722 : Forces 13 101 13 [1,7,10,0,9,11,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224286 : Forces 13 101 12 [1,7,10,0,9,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317721⟩, True.intro⟩, step317722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317723 : Forces 13 101 13 [1,7,10,0,9,0,5,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step386795 : Forces 13 101 14 [1,7,10,12,9,0,5,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step386796 : Forces 13 101 14 [1,7,10,12,9,13,5,11,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step386797 : Forces 13 101 14 [1,7,10,12,9,0,5,11,3,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step317724 : Forces 13 101 13 [1,7,10,12,9,0,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317725 : Forces 13 101 13 [1,7,10,0,9,12,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317726 : Forces 13 101 13 [1,7,10,0,9,0,5,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224287 : Forces 13 101 12 [1,7,10,0,9,0,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317724⟩, True.intro⟩, step317725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224288 : Forces 13 101 12 [1,7,10,0,9,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145388 : Forces 13 101 11 [1,7,10,0,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224285⟩, True.intro⟩, step224286⟩, True.intro⟩, step224287⟩, True.intro⟩, step224288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224289 : Forces 13 101 12 [1,7,0,10,9,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step224290 : Forces 13 101 12 [1,7,11,10,9,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317727 : Forces 13 101 13 [1,7,0,10,9,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317728 : Forces 13 101 13 [1,7,12,10,9,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step317729 : Forces 13 101 13 [1,7,0,10,9,11,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step317730 : Forces 13 101 13 [1,7,0,10,9,11,5,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224291 : Forces 13 101 12 [1,7,0,10,9,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317729⟩, True.intro⟩, step317730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224292 : Forces 13 101 12 [1,7,0,10,9,0,5,11,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step224293 : Forces 13 101 12 [1,7,0,10,9,0,5,0,3,11,4,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step145389 : Forces 13 101 11 [1,7,0,10,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224290⟩, True.intro⟩, True.intro⟩, step224291⟩, True.intro⟩, step224292⟩, True.intro⟩, step224293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224294 : Forces 13 101 12 [1,7,0,0,9,10,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224295 : Forces 13 101 12 [1,7,11,0,9,10,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step317731 : Forces 13 101 13 [1,7,0,11,9,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317732 : Forces 13 101 13 [1,7,12,11,9,10,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step317733 : Forces 13 101 13 [1,7,0,11,9,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317734 : Forces 13 101 13 [1,7,0,11,9,10,5,0,3,12,4,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step224296 : Forces 13 101 12 [1,7,0,11,9,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317733⟩, True.intro⟩, step317734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224297 : Forces 13 101 12 [1,7,0,0,9,10,5,11,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step224298 : Forces 13 101 12 [1,7,0,0,9,10,5,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145390 : Forces 13 101 11 [1,7,0,0,9,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224295⟩, step224296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224297⟩, True.intro⟩, step224298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224299 : Forces 13 101 12 [1,7,0,0,9,0,5,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step224300 : Forces 13 101 12 [1,7,11,0,9,0,5,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step224301 : Forces 13 101 12 [1,7,0,11,9,0,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314398834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step224302 : Forces 13 101 12 [1,7,0,0,9,11,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step224303 : Forces 13 101 12 [1,7,0,0,9,0,5,10,3,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step145391 : Forces 13 101 11 [1,7,0,0,9,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224300⟩, step224301⟩, True.intro⟩, step224302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145392 : Forces 13 101 11 [1,7,0,0,9,0,5,0,3,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84348 : Forces 13 101 10 [1,7,0,0,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145388⟩, step145389⟩, True.intro⟩, step145390⟩, True.intro⟩, step145391⟩, True.intro⟩, step145392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145393 : Forces 13 101 11 [1,7,0,0,0,9,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step224304 : Forces 13 101 12 [1,7,10,0,0,9,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317735 : Forces 13 101 13 [1,7,10,11,0,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317736 : Forces 13 101 13 [1,7,10,11,12,9,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step317737 : Forces 13 101 13 [1,7,10,11,0,9,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step317738 : Forces 13 101 13 [1,7,10,11,0,9,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224305 : Forces 13 101 12 [1,7,10,11,0,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317736⟩, True.intro⟩, True.intro⟩, step317737⟩, True.intro⟩, step317738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317739 : Forces 13 101 13 [1,7,10,0,11,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386798 : Forces 13 101 14 [1,7,10,12,11,9,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386799 : Forces 13 101 14 [1,7,10,12,11,9,5,13,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step386800 : Forces 13 101 14 [1,7,10,12,11,9,5,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317740 : Forces 13 101 13 [1,7,10,12,11,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386799⟩, True.intro⟩, step386800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317741 : Forces 13 101 13 [1,7,10,0,11,9,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step317742 : Forces 13 101 13 [1,7,10,0,11,9,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224306 : Forces 13 101 12 [1,7,10,0,11,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317741⟩, True.intro⟩, step317742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224307 : Forces 13 101 12 [1,7,10,0,0,9,5,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224308 : Forces 13 101 12 [1,7,10,0,0,9,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145394 : Forces 13 101 11 [1,7,10,0,0,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224305⟩, step224306⟩, True.intro⟩, True.intro⟩, step224307⟩, True.intro⟩, step224308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224309 : Forces 13 101 12 [1,7,0,10,0,9,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317743 : Forces 13 101 13 [1,7,11,10,0,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317744 : Forces 13 101 13 [1,7,11,10,12,9,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step317745 : Forces 13 101 13 [1,7,11,10,0,9,5,12,3,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step317746 : Forces 13 101 13 [1,7,11,10,0,9,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224310 : Forces 13 101 12 [1,7,11,10,0,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317744⟩, True.intro⟩, True.intro⟩, step317745⟩, True.intro⟩, step317746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317747 : Forces 13 101 13 [1,7,0,10,11,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317748 : Forces 13 101 13 [1,7,12,10,11,9,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step317749 : Forces 13 101 13 [1,7,0,10,11,9,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step317750 : Forces 13 101 13 [1,7,0,10,11,9,5,0,3,12,4,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step224311 : Forces 13 101 12 [1,7,0,10,11,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317749⟩, True.intro⟩, step317750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224312 : Forces 13 101 12 [1,7,0,10,0,9,5,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224313 : Forces 13 101 12 [1,7,0,10,0,9,5,0,3,11,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step145395 : Forces 13 101 11 [1,7,0,10,0,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224310⟩, True.intro⟩, step224311⟩, True.intro⟩, True.intro⟩, step224312⟩, True.intro⟩, step224313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224314 : Forces 13 101 12 [1,7,0,0,10,9,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224315 : Forces 13 101 12 [1,7,11,0,10,9,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step317751 : Forces 13 101 13 [1,7,0,11,10,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317752 : Forces 13 101 13 [1,7,12,11,10,9,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step386801 : Forces 13 101 14 [1,7,0,11,10,9,5,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386802 : Forces 13 101 14 [1,7,13,11,10,9,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step386803 : Forces 13 101 14 [1,7,0,11,10,9,5,12,3,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step317753 : Forces 13 101 13 [1,7,0,11,10,9,5,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317754 : Forces 13 101 13 [1,7,0,11,10,9,5,0,3,12,4,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step224316 : Forces 13 101 12 [1,7,0,11,10,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317753⟩, True.intro⟩, step317754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224317 : Forces 13 101 12 [1,7,0,0,10,9,5,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224318 : Forces 13 101 12 [1,7,0,0,10,9,5,0,3,11,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step145396 : Forces 13 101 11 [1,7,0,0,10,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224315⟩, step224316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224317⟩, True.intro⟩, step224318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145397 : Forces 13 101 11 [1,7,0,0,0,9,5,10,3,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0xc98a48c5205a8e4cf2c418820c2),(555,p 0x64c52452903cb24418820c2),(2778,p 0x59218c6)] ?_
  decide +kernel

theorem step145398 : Forces 13 101 11 [1,7,0,0,0,9,5,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step84349 : Forces 13 101 10 [1,7,0,0,0,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145394⟩, step145395⟩, step145396⟩, True.intro⟩, True.intro⟩, step145397⟩, True.intro⟩, step145398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84350 : Forces 13 101 10 [1,7,0,0,0,0,5,9,3,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x326292314818a3934cf2c518828c2),(323,p 0x19314914a4133cb24418820c2),(1613,p 0x1a59218c6),(322,p 0x1218c6)] ?_
  decide +kernel

theorem step84351 : Forces 13 101 10 [1,7,0,0,0,0,5,0,3,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40648 : Forces 13 101 9 [1,7,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84346⟩, step84347⟩, step84348⟩, step84349⟩, True.intro⟩, step84350⟩, True.intro⟩, step84351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18355 : Forces 13 101 8 [1,7,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step40648
  decide +kernel

theorem step40649 : Forces 13 101 9 [1,0,7,0,0,0,5,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step145399 : Forces 13 101 11 [1,8,7,0,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step224319 : Forces 13 101 12 [1,8,7,10,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step317755 : Forces 13 101 13 [1,8,7,10,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317756 : Forces 13 101 13 [1,8,7,10,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step317757 : Forces 13 101 13 [1,8,7,10,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step317758 : Forces 13 101 13 [1,8,7,10,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step224320 : Forces 13 101 12 [1,8,7,10,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317756⟩, True.intro⟩, step317757⟩, True.intro⟩, step317758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224321 : Forces 13 101 12 [1,8,7,10,0,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224322 : Forces 13 101 12 [1,8,7,10,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224323 : Forces 13 101 12 [1,8,7,10,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step145400 : Forces 13 101 11 [1,8,7,10,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224320⟩, step224321⟩, True.intro⟩, step224322⟩, True.intro⟩, step224323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224324 : Forces 13 101 12 [1,8,7,0,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317759 : Forces 13 101 13 [1,8,7,11,10,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317760 : Forces 13 101 13 [1,8,7,11,10,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step317761 : Forces 13 101 13 [1,8,7,11,10,0,5,12,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step317762 : Forces 13 101 13 [1,8,7,11,10,0,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224325 : Forces 13 101 12 [1,8,7,11,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317760⟩, True.intro⟩, step317761⟩, True.intro⟩, step317762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224326 : Forces 13 101 12 [1,8,7,0,10,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224327 : Forces 13 101 12 [1,8,7,0,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224328 : Forces 13 101 12 [1,8,7,0,10,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step145401 : Forces 13 101 11 [1,8,7,0,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224325⟩, True.intro⟩, step224326⟩, True.intro⟩, step224327⟩, True.intro⟩, step224328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145402 : Forces 13 101 11 [1,8,7,0,0,10,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145403 : Forces 13 101 11 [1,8,7,0,0,0,5,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145404 : Forces 13 101 11 [1,8,7,0,0,0,5,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step84352 : Forces 13 101 10 [1,8,7,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145400⟩, step145401⟩, step145402⟩, True.intro⟩, step145403⟩, True.intro⟩, step145404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40650 : Forces 13 101 9 [1,8,7,0,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84352
  decide +kernel

theorem step84353 : Forces 13 101 10 [1,0,7,8,0,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step224329 : Forces 13 101 12 [1,9,7,8,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step317763 : Forces 13 101 13 [1,9,7,8,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317764 : Forces 13 101 13 [1,9,7,8,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317765 : Forces 13 101 13 [1,9,7,8,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step317766 : Forces 13 101 13 [1,9,7,8,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224330 : Forces 13 101 12 [1,9,7,8,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317764⟩, True.intro⟩, step317765⟩, True.intro⟩, step317766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224331 : Forces 13 101 12 [1,9,7,8,0,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224332 : Forces 13 101 12 [1,9,7,8,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step224333 : Forces 13 101 12 [1,9,7,8,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145405 : Forces 13 101 11 [1,9,7,8,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224330⟩, step224331⟩, True.intro⟩, step224332⟩, True.intro⟩, step224333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84354 : Forces 13 101 10 [1,9,7,8,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145405
  decide +kernel

theorem step84355 : Forces 13 101 10 [1,0,7,8,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84356 : Forces 13 101 10 [1,0,7,8,0,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step84357 : Forces 13 101 10 [1,0,7,8,0,0,5,9,3,0,4,2] [] Required := by
  refine priced 5002 [(326,p 0x19314918a40c51c9a639481ca3162882),(109,p 0x19314918a40a51c99e294814a3122082),(217,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step84358 : Forces 13 101 10 [1,0,7,8,0,0,5,0,3,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step40651 : Forces 13 101 9 [1,0,7,8,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84354⟩, True.intro⟩, True.intro⟩, step84355⟩, step84356⟩, True.intro⟩, step84357⟩, True.intro⟩, step84358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84359 : Forces 13 101 10 [1,0,7,0,8,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step224334 : Forces 13 101 12 [1,9,7,0,8,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317767 : Forces 13 101 13 [1,9,7,11,8,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317768 : Forces 13 101 13 [1,9,7,11,8,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317769 : Forces 13 101 13 [1,9,7,11,8,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step317770 : Forces 13 101 13 [1,9,7,11,8,0,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224335 : Forces 13 101 12 [1,9,7,11,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317768⟩, True.intro⟩, step317769⟩, True.intro⟩, step317770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224336 : Forces 13 101 12 [1,9,7,0,8,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224337 : Forces 13 101 12 [1,9,7,0,8,0,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step224338 : Forces 13 101 12 [1,9,7,0,8,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145406 : Forces 13 101 11 [1,9,7,0,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224335⟩, True.intro⟩, step224336⟩, True.intro⟩, step224337⟩, True.intro⟩, step224338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84360 : Forces 13 101 10 [1,9,7,0,8,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145406
  decide +kernel

theorem step145407 : Forces 13 101 11 [1,0,7,9,8,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step145408 : Forces 13 101 11 [1,10,7,9,8,0,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step145409 : Forces 13 101 11 [1,0,7,9,8,10,5,0,3,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step145410 : Forces 13 101 11 [1,0,7,9,8,0,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441881cc3162882),(208,p 0x64c5246290314726418a1cc4162882)] ?_
  decide +kernel

theorem step145411 : Forces 13 101 11 [1,0,7,9,8,0,5,0,3,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step84361 : Forces 13 101 10 [1,0,7,9,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145409⟩, True.intro⟩, step145410⟩, True.intro⟩, step145411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145412 : Forces 13 101 11 [1,0,7,0,8,9,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145413 : Forces 13 101 11 [1,10,7,0,8,9,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step145414 : Forces 13 101 11 [1,0,7,10,8,9,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step145415 : Forces 13 101 11 [1,0,7,0,8,9,5,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145416 : Forces 13 101 11 [1,0,7,0,8,9,5,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step84362 : Forces 13 101 10 [1,0,7,0,8,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145413⟩, True.intro⟩, step145414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145415⟩, True.intro⟩, step145416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84363 : Forces 13 101 10 [1,0,7,0,8,0,5,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84364 : Forces 13 101 10 [1,0,7,0,8,0,5,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40652 : Forces 13 101 9 [1,0,7,0,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84360⟩, True.intro⟩, step84361⟩, True.intro⟩, step84362⟩, True.intro⟩, step84363⟩, True.intro⟩, step84364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84365 : Forces 13 101 10 [1,0,7,0,0,8,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step224339 : Forces 13 101 12 [1,9,7,0,0,8,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step224340 : Forces 13 101 12 [1,9,7,11,0,8,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step317771 : Forces 13 101 13 [1,9,7,0,11,8,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317772 : Forces 13 101 13 [1,9,7,12,11,8,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step317773 : Forces 13 101 13 [1,9,7,0,11,8,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step317774 : Forces 13 101 13 [1,9,7,0,11,8,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224341 : Forces 13 101 12 [1,9,7,0,11,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317773⟩, True.intro⟩, step317774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224342 : Forces 13 101 12 [1,9,7,0,0,8,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step224343 : Forces 13 101 12 [1,9,7,0,0,8,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145417 : Forces 13 101 11 [1,9,7,0,0,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224340⟩, step224341⟩, True.intro⟩, True.intro⟩, step224342⟩, True.intro⟩, step224343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84366 : Forces 13 101 10 [1,9,7,0,0,8,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145417
  decide +kernel

theorem step84367 : Forces 13 101 10 [1,0,7,9,0,8,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145418 : Forces 13 101 11 [1,0,7,0,9,8,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145419 : Forces 13 101 11 [1,10,7,0,9,8,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step145420 : Forces 13 101 11 [1,0,7,10,9,8,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step145421 : Forces 13 101 11 [1,0,7,0,9,8,5,10,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145422 : Forces 13 101 11 [1,0,7,0,9,8,5,0,3,10,4,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step84368 : Forces 13 101 10 [1,0,7,0,9,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145419⟩, True.intro⟩, step145420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145421⟩, True.intro⟩, step145422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84369 : Forces 13 101 10 [1,0,7,0,0,8,5,9,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c524529044d1483122082)] ?_
  decide +kernel

theorem step84370 : Forces 13 101 10 [1,0,7,0,0,8,5,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step40653 : Forces 13 101 9 [1,0,7,0,0,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84366⟩, True.intro⟩, step84367⟩, step84368⟩, True.intro⟩, True.intro⟩, step84369⟩, True.intro⟩, step84370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40654 : Forces 13 101 9 [1,0,7,0,0,0,5,8,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x326292314818a3934cf1883162882),(1,p 0x14a50f2c910830e1882)] ?_
  decide +kernel

theorem step40655 : Forces 13 101 9 [1,0,7,0,0,0,5,0,3,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step18356 : Forces 13 101 8 [1,0,7,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40650⟩, True.intro⟩, step40651⟩, step40652⟩, step40653⟩, True.intro⟩, step40654⟩, True.intro⟩, step40655⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
