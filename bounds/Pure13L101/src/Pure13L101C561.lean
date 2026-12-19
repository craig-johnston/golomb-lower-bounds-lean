import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62880 : Forces 13 101 10 [1,3,0,0,0,0,6,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step116401 : Forces 13 101 11 [1,3,9,0,0,0,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step116402 : Forces 13 101 11 [1,3,9,10,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step185558 : Forces 13 101 12 [1,3,9,0,10,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step185559 : Forces 13 101 12 [1,3,9,11,10,0,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step409641 : Forces 13 101 15 [1,3,9,0,10,11,6,0,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409642 : Forces 13 101 15 [1,3,9,14,10,11,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step434648 : Forces 13 101 16 [1,3,9,0,10,11,6,14,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434649 : Forces 13 101 16 [1,3,9,15,10,11,6,14,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434650 : Forces 13 101 16 [1,3,9,0,10,11,6,14,8,15,2,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step409643 : Forces 13 101 15 [1,3,9,0,10,11,6,14,8,0,2,5] [] Required := by
  refine splitGap ?_ step434648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409644 : Forces 13 101 15 [1,3,9,0,10,11,6,0,8,14,2,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step360411 : Forces 13 101 14 [1,3,9,0,10,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step409641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409643⟩, True.intro⟩, step409644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273803 : Forces 13 101 13 [1,3,9,0,10,11,6,0,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360411
  decide +kernel

theorem step185560 : Forces 13 101 12 [1,3,9,0,10,11,6,0,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step273803
  decide +kernel

theorem step409645 : Forces 13 101 15 [1,3,9,0,10,0,6,11,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409646 : Forces 13 101 15 [1,3,9,14,10,0,6,11,8,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x192d491e318a)] ?_
  decide +kernel

theorem step434651 : Forces 13 101 16 [1,3,9,0,10,14,6,11,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434652 : Forces 13 101 16 [1,3,9,15,10,14,6,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step434653 : Forces 13 101 16 [1,3,9,0,10,14,6,11,8,15,2,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step409647 : Forces 13 101 15 [1,3,9,0,10,14,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step434651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409648 : Forces 13 101 15 [1,3,9,0,10,0,6,11,8,14,2,5] [] Required := by
  refine priced 5 [(1,p 0x44731458841842082102)] ?_
  decide +kernel

theorem step360412 : Forces 13 101 14 [1,3,9,0,10,0,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step409645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409646⟩, True.intro⟩, step409647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273804 : Forces 13 101 13 [1,3,9,0,10,0,6,11,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360412
  decide +kernel

theorem step185561 : Forces 13 101 12 [1,3,9,0,10,0,6,11,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step273804
  decide +kernel

theorem step185562 : Forces 13 101 12 [1,3,9,0,10,0,6,0,8,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116403 : Forces 13 101 11 [1,3,9,0,10,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185559⟩, True.intro⟩, step185560⟩, True.intro⟩, step185561⟩, True.intro⟩, step185562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116404 : Forces 13 101 11 [1,3,9,0,0,10,6,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a942108162108),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step116405 : Forces 13 101 11 [1,3,9,0,0,0,6,10,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x64c52489e58841842082102),(1666,p 0x6962108)] ?_
  decide +kernel

theorem step116406 : Forces 13 101 11 [1,3,9,0,0,0,6,0,8,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62881 : Forces 13 101 10 [1,3,9,0,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116402⟩, step116403⟩, step116404⟩, True.intro⟩, step116405⟩, True.intro⟩, step116406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116407 : Forces 13 101 11 [1,3,0,9,0,0,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116408 : Forces 13 101 11 [1,3,10,9,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x64b52499283913c62902946),(1,p 0x325a924c941c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step185563 : Forces 13 101 12 [1,3,0,9,10,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185564 : Forces 13 101 12 [1,3,11,9,10,0,6,0,8,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step273805 : Forces 13 101 13 [1,3,0,9,10,11,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273806 : Forces 13 101 13 [1,3,12,9,10,11,6,0,8,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360413 : Forces 13 101 14 [1,3,0,9,10,11,6,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360414 : Forces 13 101 14 [1,3,13,9,10,11,6,12,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360415 : Forces 13 101 14 [1,3,0,9,10,11,6,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273807 : Forces 13 101 13 [1,3,0,9,10,11,6,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273808 : Forces 13 101 13 [1,3,0,9,10,11,6,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185565 : Forces 13 101 12 [1,3,0,9,10,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273807⟩, True.intro⟩, step273808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185566 : Forces 13 101 12 [1,3,0,9,10,0,6,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185567 : Forces 13 101 12 [1,3,0,9,10,0,6,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116409 : Forces 13 101 11 [1,3,0,9,10,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185564⟩, True.intro⟩, True.intro⟩, step185565⟩, True.intro⟩, step185566⟩, True.intro⟩, step185567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185568 : Forces 13 101 12 [1,3,0,9,0,10,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step273809 : Forces 13 101 13 [1,3,11,9,0,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step273810 : Forces 13 101 13 [1,3,11,9,12,10,6,0,8,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step273811 : Forces 13 101 13 [1,3,11,9,0,10,6,12,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273812 : Forces 13 101 13 [1,3,11,9,0,10,6,0,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185569 : Forces 13 101 12 [1,3,11,9,0,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273810⟩, True.intro⟩, True.intro⟩, step273811⟩, True.intro⟩, step273812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273813 : Forces 13 101 13 [1,3,0,9,11,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273814 : Forces 13 101 13 [1,3,12,9,11,10,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273815 : Forces 13 101 13 [1,3,0,9,11,10,6,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273816 : Forces 13 101 13 [1,3,0,9,11,10,6,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step185570 : Forces 13 101 12 [1,3,0,9,11,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273815⟩, True.intro⟩, step273816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273817 : Forces 13 101 13 [1,3,0,9,0,10,6,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273818 : Forces 13 101 13 [1,3,12,9,0,10,6,11,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360416 : Forces 13 101 14 [1,3,0,9,12,10,6,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360417 : Forces 13 101 14 [1,3,13,9,12,10,6,11,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360418 : Forces 13 101 14 [1,3,0,9,12,10,6,11,8,13,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step273819 : Forces 13 101 13 [1,3,0,9,12,10,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step360416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273820 : Forces 13 101 13 [1,3,0,9,0,10,6,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185571 : Forces 13 101 12 [1,3,0,9,0,10,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273818⟩, True.intro⟩, step273819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273821 : Forces 13 101 13 [1,3,0,9,0,10,6,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273822 : Forces 13 101 13 [1,3,12,9,0,10,6,0,8,11,2,5] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step273823 : Forces 13 101 13 [1,3,0,9,12,10,6,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step273824 : Forces 13 101 13 [1,3,0,9,0,10,6,12,8,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185572 : Forces 13 101 12 [1,3,0,9,0,10,6,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step273821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273822⟩, True.intro⟩, step273823⟩, True.intro⟩, True.intro⟩, step273824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116410 : Forces 13 101 11 [1,3,0,9,0,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185569⟩, True.intro⟩, step185570⟩, True.intro⟩, True.intro⟩, step185571⟩, True.intro⟩, step185572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185573 : Forces 13 101 12 [1,3,0,9,0,0,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185574 : Forces 13 101 12 [1,3,11,9,0,0,6,10,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step273825 : Forces 13 101 13 [1,3,0,9,11,0,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273826 : Forces 13 101 13 [1,3,12,9,11,0,6,10,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step273827 : Forces 13 101 13 [1,3,0,9,11,12,6,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273828 : Forces 13 101 13 [1,3,0,9,11,0,6,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185575 : Forces 13 101 12 [1,3,0,9,11,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273826⟩, True.intro⟩, True.intro⟩, step273827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273829 : Forces 13 101 13 [1,3,0,9,0,11,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273830 : Forces 13 101 13 [1,3,12,9,0,11,6,10,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step360419 : Forces 13 101 14 [1,3,0,9,12,11,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360420 : Forces 13 101 14 [1,3,13,9,12,11,6,10,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360421 : Forces 13 101 14 [1,3,0,9,12,11,6,10,8,13,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step273831 : Forces 13 101 13 [1,3,0,9,12,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273832 : Forces 13 101 13 [1,3,0,9,0,11,6,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step185576 : Forces 13 101 12 [1,3,0,9,0,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273830⟩, True.intro⟩, step273831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185577 : Forces 13 101 12 [1,3,0,9,0,0,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116411 : Forces 13 101 11 [1,3,0,9,0,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185574⟩, True.intro⟩, step185575⟩, step185576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116412 : Forces 13 101 11 [1,3,0,9,0,0,6,0,8,10,2,5] [] Required := by
  refine priced 10 [(1,p 0x5c941c89e314824418820c2),(1,p 0x4c841c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step62882 : Forces 13 101 10 [1,3,0,9,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116408⟩, True.intro⟩, step116409⟩, step116410⟩, True.intro⟩, step116411⟩, True.intro⟩, step116412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116413 : Forces 13 101 11 [1,3,0,0,9,0,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step185578 : Forces 13 101 12 [1,3,10,0,9,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step185579 : Forces 13 101 12 [1,3,10,11,9,0,6,0,8,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step273833 : Forces 13 101 13 [1,3,10,0,9,11,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step273834 : Forces 13 101 13 [1,3,10,12,9,11,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step273835 : Forces 13 101 13 [1,3,10,0,9,11,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273836 : Forces 13 101 13 [1,3,10,0,9,11,6,0,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185580 : Forces 13 101 12 [1,3,10,0,9,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273835⟩, True.intro⟩, step273836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273837 : Forces 13 101 13 [1,3,10,0,9,0,6,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step273838 : Forces 13 101 13 [1,3,10,12,9,0,6,11,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step434654 : Forces 13 101 16 [1,3,10,0,9,12,6,11,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434655 : Forces 13 101 16 [1,3,10,15,9,12,6,11,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step434656 : Forces 13 101 16 [1,3,10,0,9,12,6,11,8,15,2,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step409649 : Forces 13 101 15 [1,3,10,0,9,12,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step434654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360422 : Forces 13 101 14 [1,3,10,0,9,12,6,11,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409649
  decide +kernel

theorem step273839 : Forces 13 101 13 [1,3,10,0,9,12,6,11,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360422
  decide +kernel

theorem step273840 : Forces 13 101 13 [1,3,10,0,9,0,6,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185581 : Forces 13 101 12 [1,3,10,0,9,0,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273838⟩, True.intro⟩, step273839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185582 : Forces 13 101 12 [1,3,10,0,9,0,6,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116414 : Forces 13 101 11 [1,3,10,0,9,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185579⟩, True.intro⟩, step185580⟩, True.intro⟩, step185581⟩, True.intro⟩, step185582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185583 : Forces 13 101 12 [1,3,0,10,9,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185584 : Forces 13 101 12 [1,3,11,10,9,0,6,0,8,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step273841 : Forces 13 101 13 [1,3,0,10,9,11,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273842 : Forces 13 101 13 [1,3,12,10,9,11,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step273843 : Forces 13 101 13 [1,3,0,10,9,11,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273844 : Forces 13 101 13 [1,3,0,10,9,11,6,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185585 : Forces 13 101 12 [1,3,0,10,9,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273843⟩, True.intro⟩, step273844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185586 : Forces 13 101 12 [1,3,0,10,9,0,6,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185587 : Forces 13 101 12 [1,3,0,10,9,0,6,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116415 : Forces 13 101 11 [1,3,0,10,9,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185584⟩, True.intro⟩, True.intro⟩, step185585⟩, True.intro⟩, step185586⟩, True.intro⟩, step185587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185588 : Forces 13 101 12 [1,3,0,0,9,10,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step273845 : Forces 13 101 13 [1,3,11,0,9,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step360423 : Forces 13 101 14 [1,3,11,12,9,10,6,0,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360424 : Forces 13 101 14 [1,3,11,12,9,10,6,13,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step360425 : Forces 13 101 14 [1,3,11,12,9,10,6,0,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step273846 : Forces 13 101 13 [1,3,11,12,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step360423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360424⟩, True.intro⟩, step360425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360426 : Forces 13 101 14 [1,3,11,0,9,10,6,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360427 : Forces 13 101 14 [1,3,11,13,9,10,6,12,8,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360428 : Forces 13 101 14 [1,3,11,0,9,10,6,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273847 : Forces 13 101 13 [1,3,11,0,9,10,6,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273848 : Forces 13 101 13 [1,3,11,0,9,10,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185589 : Forces 13 101 12 [1,3,11,0,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273847⟩, True.intro⟩, step273848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273849 : Forces 13 101 13 [1,3,0,11,9,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273850 : Forces 13 101 13 [1,3,12,11,9,10,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273851 : Forces 13 101 13 [1,3,0,11,9,10,6,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273852 : Forces 13 101 13 [1,3,0,11,9,10,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185590 : Forces 13 101 12 [1,3,0,11,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273851⟩, True.intro⟩, step273852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185591 : Forces 13 101 12 [1,3,0,0,9,10,6,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185592 : Forces 13 101 12 [1,3,0,0,9,10,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116416 : Forces 13 101 11 [1,3,0,0,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185589⟩, step185590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185591⟩, True.intro⟩, step185592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185593 : Forces 13 101 12 [1,3,0,0,9,0,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step273853 : Forces 13 101 13 [1,3,11,0,9,0,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step360429 : Forces 13 101 14 [1,3,11,12,9,0,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449465 : Forces 13 101 18 [1,3,11,12,9,13,6,10,8,0,2,5] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449466 : Forces 13 101 18 [1,3,11,12,9,13,6,10,8,17,2,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step445351 : Forces 13 101 17 [1,3,11,12,9,13,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step449465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434657 : Forces 13 101 16 [1,3,11,12,9,13,6,10,8,0,2,5] [] Required := by
  refine advance 6 8 ?_ step445351
  decide +kernel

theorem step409650 : Forces 13 101 15 [1,3,11,12,9,13,6,10,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step434657
  decide +kernel

theorem step360430 : Forces 13 101 14 [1,3,11,12,9,13,6,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step409650
  decide +kernel

theorem step360431 : Forces 13 101 14 [1,3,11,12,9,0,6,10,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step273854 : Forces 13 101 13 [1,3,11,12,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273855 : Forces 13 101 13 [1,3,11,0,9,12,6,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273856 : Forces 13 101 13 [1,3,11,0,9,0,6,10,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185594 : Forces 13 101 12 [1,3,11,0,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273854⟩, True.intro⟩, step273855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273857 : Forces 13 101 13 [1,3,0,11,9,0,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273858 : Forces 13 101 13 [1,3,12,11,9,0,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273859 : Forces 13 101 13 [1,3,0,11,9,12,6,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273860 : Forces 13 101 13 [1,3,0,11,9,0,6,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185595 : Forces 13 101 12 [1,3,0,11,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273858⟩, True.intro⟩, True.intro⟩, step273859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273861 : Forces 13 101 13 [1,3,0,0,9,11,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273862 : Forces 13 101 13 [1,3,12,0,9,11,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360432 : Forces 13 101 14 [1,3,0,12,9,11,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360433 : Forces 13 101 14 [1,3,13,12,9,11,6,10,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360434 : Forces 13 101 14 [1,3,0,12,9,11,6,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273863 : Forces 13 101 13 [1,3,0,12,9,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273864 : Forces 13 101 13 [1,3,0,0,9,11,6,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step185596 : Forces 13 101 12 [1,3,0,0,9,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273862⟩, step273863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185597 : Forces 13 101 12 [1,3,0,0,9,0,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116417 : Forces 13 101 11 [1,3,0,0,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185594⟩, step185595⟩, True.intro⟩, step185596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116418 : Forces 13 101 11 [1,3,0,0,9,0,6,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62883 : Forces 13 101 10 [1,3,0,0,9,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116414⟩, step116415⟩, True.intro⟩, step116416⟩, True.intro⟩, step116417⟩, True.intro⟩, step116418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116419 : Forces 13 101 11 [1,3,0,0,0,9,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step185598 : Forces 13 101 12 [1,3,10,0,0,9,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step185599 : Forces 13 101 12 [1,3,10,11,0,9,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step273865 : Forces 13 101 13 [1,3,10,0,11,9,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step273866 : Forces 13 101 13 [1,3,10,12,11,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step273867 : Forces 13 101 13 [1,3,10,0,11,9,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273868 : Forces 13 101 13 [1,3,10,0,11,9,6,0,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185600 : Forces 13 101 12 [1,3,10,0,11,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273867⟩, True.intro⟩, step273868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185601 : Forces 13 101 12 [1,3,10,0,0,9,6,11,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2d4a162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step185602 : Forces 13 101 12 [1,3,10,0,0,9,6,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116420 : Forces 13 101 11 [1,3,10,0,0,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185599⟩, step185600⟩, True.intro⟩, True.intro⟩, step185601⟩, True.intro⟩, step185602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185603 : Forces 13 101 12 [1,3,0,10,0,9,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185604 : Forces 13 101 12 [1,3,11,10,0,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273869 : Forces 13 101 13 [1,3,0,10,11,9,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273870 : Forces 13 101 13 [1,3,12,10,11,9,6,0,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273871 : Forces 13 101 13 [1,3,0,10,11,9,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273872 : Forces 13 101 13 [1,3,0,10,11,9,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step185605 : Forces 13 101 12 [1,3,0,10,11,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273871⟩, True.intro⟩, step273872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273873 : Forces 13 101 13 [1,3,0,10,0,9,6,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273874 : Forces 13 101 13 [1,3,12,10,0,9,6,11,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360435 : Forces 13 101 14 [1,3,0,10,12,9,6,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360436 : Forces 13 101 14 [1,3,13,10,12,9,6,11,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360437 : Forces 13 101 14 [1,3,0,10,12,9,6,11,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273875 : Forces 13 101 13 [1,3,0,10,12,9,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step360435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273876 : Forces 13 101 13 [1,3,0,10,0,9,6,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185606 : Forces 13 101 12 [1,3,0,10,0,9,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273874⟩, True.intro⟩, step273875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273877 : Forces 13 101 13 [1,3,0,10,0,9,6,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273878 : Forces 13 101 13 [1,3,12,10,0,9,6,0,8,11,2,5] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step273879 : Forces 13 101 13 [1,3,0,10,12,9,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step273880 : Forces 13 101 13 [1,3,0,10,0,9,6,12,8,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185607 : Forces 13 101 12 [1,3,0,10,0,9,6,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step273877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273878⟩, True.intro⟩, step273879⟩, True.intro⟩, True.intro⟩, step273880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116421 : Forces 13 101 11 [1,3,0,10,0,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185604⟩, True.intro⟩, step185605⟩, True.intro⟩, True.intro⟩, step185606⟩, True.intro⟩, step185607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185608 : Forces 13 101 12 [1,3,0,0,10,9,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185609 : Forces 13 101 12 [1,3,11,0,10,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273881 : Forces 13 101 13 [1,3,0,11,10,9,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273882 : Forces 13 101 13 [1,3,12,11,10,9,6,0,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360438 : Forces 13 101 14 [1,3,0,11,10,9,6,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360439 : Forces 13 101 14 [1,3,13,11,10,9,6,12,8,0,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step360440 : Forces 13 101 14 [1,3,0,11,10,9,6,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273883 : Forces 13 101 13 [1,3,0,11,10,9,6,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273884 : Forces 13 101 13 [1,3,0,11,10,9,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185610 : Forces 13 101 12 [1,3,0,11,10,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273883⟩, True.intro⟩, step273884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185611 : Forces 13 101 12 [1,3,0,0,10,9,6,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185612 : Forces 13 101 12 [1,3,0,0,10,9,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116422 : Forces 13 101 11 [1,3,0,0,10,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185609⟩, step185610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185611⟩, True.intro⟩, step185612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185613 : Forces 13 101 12 [1,3,0,0,0,9,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185614 : Forces 13 101 12 [1,3,11,0,0,9,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273885 : Forces 13 101 13 [1,3,0,11,0,9,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273886 : Forces 13 101 13 [1,3,12,11,0,9,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360441 : Forces 13 101 14 [1,3,0,11,12,9,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360442 : Forces 13 101 14 [1,3,13,11,12,9,6,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360443 : Forces 13 101 14 [1,3,0,11,12,9,6,10,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273887 : Forces 13 101 13 [1,3,0,11,12,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273888 : Forces 13 101 13 [1,3,0,11,0,9,6,10,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185615 : Forces 13 101 12 [1,3,0,11,0,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273886⟩, True.intro⟩, step273887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273889 : Forces 13 101 13 [1,3,0,0,11,9,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273890 : Forces 13 101 13 [1,3,12,0,11,9,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360444 : Forces 13 101 14 [1,3,0,12,11,9,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360445 : Forces 13 101 14 [1,3,13,12,11,9,6,10,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360446 : Forces 13 101 14 [1,3,0,12,11,9,6,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273891 : Forces 13 101 13 [1,3,0,12,11,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273892 : Forces 13 101 13 [1,3,0,0,11,9,6,10,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step185616 : Forces 13 101 12 [1,3,0,0,11,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273890⟩, step273891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185617 : Forces 13 101 12 [1,3,0,0,0,9,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116423 : Forces 13 101 11 [1,3,0,0,0,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185614⟩, step185615⟩, step185616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116424 : Forces 13 101 11 [1,3,0,0,0,9,6,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62884 : Forces 13 101 10 [1,3,0,0,0,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116420⟩, step116421⟩, step116422⟩, True.intro⟩, True.intro⟩, step116423⟩, True.intro⟩, step116424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116425 : Forces 13 101 11 [1,3,0,0,0,0,6,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116426 : Forces 13 101 11 [1,3,10,0,0,0,6,9,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5286962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step185618 : Forces 13 101 12 [1,3,0,10,0,0,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185619 : Forces 13 101 12 [1,3,11,10,0,0,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273893 : Forces 13 101 13 [1,3,0,10,11,0,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273894 : Forces 13 101 13 [1,3,12,10,11,0,6,9,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273895 : Forces 13 101 13 [1,3,0,10,11,12,6,9,8,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step273896 : Forces 13 101 13 [1,3,0,10,11,0,6,9,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185620 : Forces 13 101 12 [1,3,0,10,11,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273894⟩, True.intro⟩, True.intro⟩, step273895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185621 : Forces 13 101 12 [1,3,0,10,0,11,6,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185622 : Forces 13 101 12 [1,3,0,10,0,0,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116427 : Forces 13 101 11 [1,3,0,10,0,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185619⟩, True.intro⟩, step185620⟩, step185621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185623 : Forces 13 101 12 [1,3,0,0,10,0,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185624 : Forces 13 101 12 [1,3,11,0,10,0,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273897 : Forces 13 101 13 [1,3,0,11,10,0,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273898 : Forces 13 101 13 [1,3,12,11,10,0,6,9,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step360447 : Forces 13 101 14 [1,3,0,11,10,12,6,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360448 : Forces 13 101 14 [1,3,13,11,10,12,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360449 : Forces 13 101 14 [1,3,0,11,10,12,6,9,8,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step273899 : Forces 13 101 13 [1,3,0,11,10,12,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273900 : Forces 13 101 13 [1,3,0,11,10,0,6,9,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185625 : Forces 13 101 12 [1,3,0,11,10,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273898⟩, True.intro⟩, True.intro⟩, step273899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185626 : Forces 13 101 12 [1,3,0,0,10,11,6,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185627 : Forces 13 101 12 [1,3,0,0,10,0,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116428 : Forces 13 101 11 [1,3,0,0,10,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185624⟩, step185625⟩, True.intro⟩, step185626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185628 : Forces 13 101 12 [1,3,0,0,0,10,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185629 : Forces 13 101 12 [1,3,11,0,0,10,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273901 : Forces 13 101 13 [1,3,0,11,0,10,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273902 : Forces 13 101 13 [1,3,12,11,0,10,6,9,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step273903 : Forces 13 101 13 [1,3,0,11,12,10,6,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step273904 : Forces 13 101 13 [1,3,0,11,0,10,6,9,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185630 : Forces 13 101 12 [1,3,0,11,0,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273902⟩, True.intro⟩, step273903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273905 : Forces 13 101 13 [1,3,0,0,11,10,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273906 : Forces 13 101 13 [1,3,12,0,11,10,6,9,8,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273907 : Forces 13 101 13 [1,3,0,12,11,10,6,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step273908 : Forces 13 101 13 [1,3,0,0,11,10,6,9,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step185631 : Forces 13 101 12 [1,3,0,0,11,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273906⟩, step273907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185632 : Forces 13 101 12 [1,3,0,0,0,10,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step116429 : Forces 13 101 11 [1,3,0,0,0,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185629⟩, step185630⟩, step185631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116430 : Forces 13 101 11 [1,3,0,0,0,0,6,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62885 : Forces 13 101 10 [1,3,0,0,0,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step116425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116426⟩, step116427⟩, step116428⟩, step116429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62886 : Forces 13 101 10 [1,3,0,0,0,0,6,0,8,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29522 : Forces 13 101 9 [1,3,0,0,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step62880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62881⟩, step62882⟩, step62883⟩, step62884⟩, True.intro⟩, step62885⟩, True.intro⟩, step62886⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
