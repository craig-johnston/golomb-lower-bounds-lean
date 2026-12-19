import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22914 : Forces 13 101 9 [1,2,0,0,0,0,6,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22915 : Forces 13 101 9 [1,2,8,0,0,0,6,0,7,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step101942 : Forces 13 101 11 [1,2,0,8,0,0,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101943 : Forces 13 101 11 [1,2,10,8,0,0,6,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step167752 : Forces 13 101 12 [1,2,0,8,10,0,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167753 : Forces 13 101 12 [1,2,11,8,10,0,6,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255002 : Forces 13 101 13 [1,2,0,8,10,11,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255003 : Forces 13 101 13 [1,2,12,8,10,11,6,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step255004 : Forces 13 101 13 [1,2,0,8,10,11,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255005 : Forces 13 101 13 [1,2,0,8,10,11,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167754 : Forces 13 101 12 [1,2,0,8,10,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255004⟩, True.intro⟩, step255005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167755 : Forces 13 101 12 [1,2,0,8,10,0,6,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167756 : Forces 13 101 12 [1,2,0,8,10,0,6,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101944 : Forces 13 101 11 [1,2,0,8,10,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167753⟩, True.intro⟩, True.intro⟩, step167754⟩, True.intro⟩, step167755⟩, True.intro⟩, step167756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167757 : Forces 13 101 12 [1,2,0,8,0,10,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167758 : Forces 13 101 12 [1,2,11,8,0,10,6,0,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step255006 : Forces 13 101 13 [1,2,0,8,11,10,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255007 : Forces 13 101 13 [1,2,12,8,11,10,6,0,7,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step255008 : Forces 13 101 13 [1,2,0,8,11,10,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step255009 : Forces 13 101 13 [1,2,0,8,11,10,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167759 : Forces 13 101 12 [1,2,0,8,11,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255008⟩, True.intro⟩, step255009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255010 : Forces 13 101 13 [1,2,0,8,0,10,6,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255011 : Forces 13 101 13 [1,2,12,8,0,10,6,11,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491e3148)] ?_
  decide +kernel

theorem step349879 : Forces 13 101 14 [1,2,0,8,12,10,6,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349880 : Forces 13 101 14 [1,2,13,8,12,10,6,11,7,0,4,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step349881 : Forces 13 101 14 [1,2,0,8,12,10,6,11,7,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step255012 : Forces 13 101 13 [1,2,0,8,12,10,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255013 : Forces 13 101 13 [1,2,0,8,0,10,6,11,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167760 : Forces 13 101 12 [1,2,0,8,0,10,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step255010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255011⟩, True.intro⟩, step255012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167761 : Forces 13 101 12 [1,2,0,8,0,10,6,0,7,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step101945 : Forces 13 101 11 [1,2,0,8,0,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167758⟩, True.intro⟩, step167759⟩, True.intro⟩, True.intro⟩, step167760⟩, True.intro⟩, step167761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167762 : Forces 13 101 12 [1,2,0,8,0,0,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167763 : Forces 13 101 12 [1,2,11,8,0,0,6,10,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step255014 : Forces 13 101 13 [1,2,0,8,11,0,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255015 : Forces 13 101 13 [1,2,12,8,11,0,6,10,7,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255016 : Forces 13 101 13 [1,2,0,8,11,12,6,10,7,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255017 : Forces 13 101 13 [1,2,0,8,11,0,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167764 : Forces 13 101 12 [1,2,0,8,11,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step255014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255015⟩, True.intro⟩, True.intro⟩, step255016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167765 : Forces 13 101 12 [1,2,0,8,0,11,6,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167766 : Forces 13 101 12 [1,2,0,8,0,0,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101946 : Forces 13 101 11 [1,2,0,8,0,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167763⟩, True.intro⟩, step167764⟩, step167765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101947 : Forces 13 101 11 [1,2,0,8,0,0,6,0,7,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step51322 : Forces 13 101 10 [1,2,0,8,0,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101943⟩, True.intro⟩, step101944⟩, step101945⟩, True.intro⟩, step101946⟩, True.intro⟩, step101947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22916 : Forces 13 101 9 [1,2,0,8,0,0,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51322
  decide +kernel

theorem step101948 : Forces 13 101 11 [1,2,0,0,8,0,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167767 : Forces 13 101 12 [1,2,10,0,8,0,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step167768 : Forces 13 101 12 [1,2,10,11,8,0,6,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404337 : Forces 13 101 15 [1,2,10,0,8,11,6,0,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432373 : Forces 13 101 16 [1,2,10,14,8,11,6,0,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step432374 : Forces 13 101 16 [1,2,10,14,8,11,6,15,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step432375 : Forces 13 101 16 [1,2,10,14,8,11,6,0,7,15,4,5] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step404338 : Forces 13 101 15 [1,2,10,14,8,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step432373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432374⟩, True.intro⟩, step432375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432376 : Forces 13 101 16 [1,2,10,0,8,11,6,14,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432377 : Forces 13 101 16 [1,2,10,15,8,11,6,14,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step432378 : Forces 13 101 16 [1,2,10,0,8,11,6,14,7,15,4,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step404339 : Forces 13 101 15 [1,2,10,0,8,11,6,14,7,0,4,5] [] Required := by
  refine splitGap ?_ step432376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404340 : Forces 13 101 15 [1,2,10,0,8,11,6,0,7,14,4,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step349882 : Forces 13 101 14 [1,2,10,0,8,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step404337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404339⟩, True.intro⟩, step404340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255018 : Forces 13 101 13 [1,2,10,0,8,11,6,0,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349882
  decide +kernel

theorem step167769 : Forces 13 101 12 [1,2,10,0,8,11,6,0,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255018
  decide +kernel

theorem step404341 : Forces 13 101 15 [1,2,10,0,8,0,6,11,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404342 : Forces 13 101 15 [1,2,10,14,8,0,6,11,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step432379 : Forces 13 101 16 [1,2,10,0,8,14,6,11,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432380 : Forces 13 101 16 [1,2,10,15,8,14,6,11,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step432381 : Forces 13 101 16 [1,2,10,0,8,14,6,11,7,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404343 : Forces 13 101 15 [1,2,10,0,8,14,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step432379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404344 : Forces 13 101 15 [1,2,10,0,8,0,6,11,7,14,4,5] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step349883 : Forces 13 101 14 [1,2,10,0,8,0,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step404341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404342⟩, True.intro⟩, step404343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255019 : Forces 13 101 13 [1,2,10,0,8,0,6,11,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349883
  decide +kernel

theorem step167770 : Forces 13 101 12 [1,2,10,0,8,0,6,11,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255019
  decide +kernel

theorem step167771 : Forces 13 101 12 [1,2,10,0,8,0,6,0,7,11,4,5] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step101949 : Forces 13 101 11 [1,2,10,0,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167768⟩, True.intro⟩, step167769⟩, True.intro⟩, step167770⟩, True.intro⟩, step167771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167772 : Forces 13 101 12 [1,2,0,10,8,0,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167773 : Forces 13 101 12 [1,2,11,10,8,0,6,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step255020 : Forces 13 101 13 [1,2,0,10,8,11,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255021 : Forces 13 101 13 [1,2,12,10,8,11,6,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step255022 : Forces 13 101 13 [1,2,0,10,8,11,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step255023 : Forces 13 101 13 [1,2,0,10,8,11,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step167774 : Forces 13 101 12 [1,2,0,10,8,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255022⟩, True.intro⟩, step255023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167775 : Forces 13 101 12 [1,2,0,10,8,0,6,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167776 : Forces 13 101 12 [1,2,0,10,8,0,6,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101950 : Forces 13 101 11 [1,2,0,10,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167773⟩, True.intro⟩, True.intro⟩, step167774⟩, True.intro⟩, step167775⟩, True.intro⟩, step167776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167777 : Forces 13 101 12 [1,2,0,0,8,10,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255024 : Forces 13 101 13 [1,2,11,0,8,10,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255025 : Forces 13 101 13 [1,2,11,12,8,10,6,0,7,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step255026 : Forces 13 101 13 [1,2,11,0,8,10,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255027 : Forces 13 101 13 [1,2,11,0,8,10,6,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167778 : Forces 13 101 12 [1,2,11,0,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255026⟩, True.intro⟩, step255027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255028 : Forces 13 101 13 [1,2,0,11,8,10,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255029 : Forces 13 101 13 [1,2,12,11,8,10,6,0,7,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step255030 : Forces 13 101 13 [1,2,0,11,8,10,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step255031 : Forces 13 101 13 [1,2,0,11,8,10,6,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167779 : Forces 13 101 12 [1,2,0,11,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255030⟩, True.intro⟩, step255031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167780 : Forces 13 101 12 [1,2,0,0,8,10,6,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167781 : Forces 13 101 12 [1,2,0,0,8,10,6,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101951 : Forces 13 101 11 [1,2,0,0,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167778⟩, step167779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167780⟩, True.intro⟩, step167781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167782 : Forces 13 101 12 [1,2,0,0,8,0,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step255032 : Forces 13 101 13 [1,2,11,0,8,0,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step255033 : Forces 13 101 13 [1,2,11,12,8,0,6,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step432382 : Forces 13 101 16 [1,2,11,0,8,12,6,10,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432383 : Forces 13 101 16 [1,2,11,15,8,12,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step432384 : Forces 13 101 16 [1,2,11,0,8,12,6,10,7,15,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step404345 : Forces 13 101 15 [1,2,11,0,8,12,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step432382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349884 : Forces 13 101 14 [1,2,11,0,8,12,6,10,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404345
  decide +kernel

theorem step255034 : Forces 13 101 13 [1,2,11,0,8,12,6,10,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step349884
  decide +kernel

theorem step255035 : Forces 13 101 13 [1,2,11,0,8,0,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167783 : Forces 13 101 12 [1,2,11,0,8,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step255032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255033⟩, True.intro⟩, step255034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255036 : Forces 13 101 13 [1,2,0,11,8,0,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255037 : Forces 13 101 13 [1,2,12,11,8,0,6,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step349885 : Forces 13 101 14 [1,2,0,11,8,12,6,10,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349886 : Forces 13 101 14 [1,2,13,11,8,12,6,10,7,0,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step349887 : Forces 13 101 14 [1,2,0,11,8,12,6,10,7,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step255038 : Forces 13 101 13 [1,2,0,11,8,12,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step349885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255039 : Forces 13 101 13 [1,2,0,11,8,0,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167784 : Forces 13 101 12 [1,2,0,11,8,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step255036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255037⟩, True.intro⟩, True.intro⟩, step255038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167785 : Forces 13 101 12 [1,2,0,0,8,11,6,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167786 : Forces 13 101 12 [1,2,0,0,8,0,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101952 : Forces 13 101 11 [1,2,0,0,8,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167783⟩, step167784⟩, True.intro⟩, step167785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167787 : Forces 13 101 12 [1,2,0,0,8,0,6,0,7,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167788 : Forces 13 101 12 [1,2,11,0,8,0,6,0,7,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167789 : Forces 13 101 12 [1,2,0,11,8,0,6,0,7,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step167790 : Forces 13 101 12 [1,2,0,0,8,11,6,0,7,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step167791 : Forces 13 101 12 [1,2,0,0,8,0,6,11,7,10,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step101953 : Forces 13 101 11 [1,2,0,0,8,0,6,0,7,10,4,5] [] Required := by
  refine splitGap ?_ step167787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167788⟩, step167789⟩, True.intro⟩, step167790⟩, True.intro⟩, step167791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51323 : Forces 13 101 10 [1,2,0,0,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101949⟩, step101950⟩, True.intro⟩, step101951⟩, True.intro⟩, step101952⟩, True.intro⟩, step101953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22917 : Forces 13 101 9 [1,2,0,0,8,0,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51323
  decide +kernel

theorem step101954 : Forces 13 101 11 [1,2,0,0,0,8,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step101955 : Forces 13 101 11 [1,2,10,0,0,8,6,0,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step167792 : Forces 13 101 12 [1,2,0,10,0,8,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167793 : Forces 13 101 12 [1,2,11,10,0,8,6,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step255040 : Forces 13 101 13 [1,2,0,10,11,8,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255041 : Forces 13 101 13 [1,2,12,10,11,8,6,0,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step255042 : Forces 13 101 13 [1,2,0,10,11,8,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step255043 : Forces 13 101 13 [1,2,0,10,11,8,6,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167794 : Forces 13 101 12 [1,2,0,10,11,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255042⟩, True.intro⟩, step255043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255044 : Forces 13 101 13 [1,2,0,10,0,8,6,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255045 : Forces 13 101 13 [1,2,12,10,0,8,6,11,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step349888 : Forces 13 101 14 [1,2,0,10,12,8,6,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349889 : Forces 13 101 14 [1,2,13,10,12,8,6,11,7,0,4,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step349890 : Forces 13 101 14 [1,2,0,10,12,8,6,11,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255046 : Forces 13 101 13 [1,2,0,10,12,8,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255047 : Forces 13 101 13 [1,2,0,10,0,8,6,11,7,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step167795 : Forces 13 101 12 [1,2,0,10,0,8,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step255044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255045⟩, True.intro⟩, step255046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167796 : Forces 13 101 12 [1,2,0,10,0,8,6,0,7,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step101956 : Forces 13 101 11 [1,2,0,10,0,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167793⟩, True.intro⟩, step167794⟩, True.intro⟩, True.intro⟩, step167795⟩, True.intro⟩, step167796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167797 : Forces 13 101 12 [1,2,0,0,10,8,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167798 : Forces 13 101 12 [1,2,11,0,10,8,6,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step255048 : Forces 13 101 13 [1,2,0,11,10,8,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255049 : Forces 13 101 13 [1,2,12,11,10,8,6,0,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step255050 : Forces 13 101 13 [1,2,0,11,10,8,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255051 : Forces 13 101 13 [1,2,0,11,10,8,6,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167799 : Forces 13 101 12 [1,2,0,11,10,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step255048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255050⟩, True.intro⟩, step255051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167800 : Forces 13 101 12 [1,2,0,0,10,8,6,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167801 : Forces 13 101 12 [1,2,0,0,10,8,6,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101957 : Forces 13 101 11 [1,2,0,0,10,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167798⟩, step167799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167800⟩, True.intro⟩, step167801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167802 : Forces 13 101 12 [1,2,0,0,0,8,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167803 : Forces 13 101 12 [1,2,11,0,0,8,6,10,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step255052 : Forces 13 101 13 [1,2,0,11,0,8,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255053 : Forces 13 101 13 [1,2,12,11,0,8,6,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255054 : Forces 13 101 13 [1,2,0,11,12,8,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255055 : Forces 13 101 13 [1,2,0,11,0,8,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167804 : Forces 13 101 12 [1,2,0,11,0,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step255052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255053⟩, True.intro⟩, step255054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255056 : Forces 13 101 13 [1,2,0,0,11,8,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255057 : Forces 13 101 13 [1,2,12,0,11,8,6,10,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step255058 : Forces 13 101 13 [1,2,0,12,11,8,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255059 : Forces 13 101 13 [1,2,0,0,11,8,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167805 : Forces 13 101 12 [1,2,0,0,11,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step255056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255057⟩, step255058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167806 : Forces 13 101 12 [1,2,0,0,0,8,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step101958 : Forces 13 101 11 [1,2,0,0,0,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167803⟩, step167804⟩, step167805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101959 : Forces 13 101 11 [1,2,0,0,0,8,6,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51324 : Forces 13 101 10 [1,2,0,0,0,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101955⟩, step101956⟩, step101957⟩, True.intro⟩, True.intro⟩, step101958⟩, True.intro⟩, step101959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22918 : Forces 13 101 9 [1,2,0,0,0,8,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51324
  decide +kernel

theorem step101960 : Forces 13 101 11 [1,2,0,0,0,0,6,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step101961 : Forces 13 101 11 [1,2,10,0,0,0,6,8,7,0,4,5] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40b51c9a268a41852082902),(2143,p 0xa5287962108)] ?_
  decide +kernel

theorem step167807 : Forces 13 101 12 [1,2,0,10,0,0,6,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167808 : Forces 13 101 12 [1,2,11,10,0,0,6,8,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step167809 : Forces 13 101 12 [1,2,0,10,11,0,6,8,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step255060 : Forces 13 101 13 [1,2,0,10,0,11,6,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255061 : Forces 13 101 13 [1,2,12,10,0,11,6,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349891 : Forces 13 101 14 [1,2,0,10,12,11,6,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349892 : Forces 13 101 14 [1,2,13,10,12,11,6,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349893 : Forces 13 101 14 [1,2,0,10,12,11,6,8,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255062 : Forces 13 101 13 [1,2,0,10,12,11,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255063 : Forces 13 101 13 [1,2,0,10,0,11,6,8,7,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step167810 : Forces 13 101 12 [1,2,0,10,0,11,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step255060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255061⟩, True.intro⟩, step255062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167811 : Forces 13 101 12 [1,2,0,10,0,0,6,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101962 : Forces 13 101 11 [1,2,0,10,0,0,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167808⟩, True.intro⟩, step167809⟩, step167810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167812 : Forces 13 101 12 [1,2,0,0,10,0,6,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167813 : Forces 13 101 12 [1,2,11,0,10,0,6,8,7,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167814 : Forces 13 101 12 [1,2,0,11,10,0,6,8,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step167815 : Forces 13 101 12 [1,2,0,0,10,11,6,8,7,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step167816 : Forces 13 101 12 [1,2,0,0,10,0,6,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101963 : Forces 13 101 11 [1,2,0,0,10,0,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167813⟩, step167814⟩, True.intro⟩, step167815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167817 : Forces 13 101 12 [1,2,0,0,0,10,6,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167818 : Forces 13 101 12 [1,2,11,0,0,10,6,8,7,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255064 : Forces 13 101 13 [1,2,0,11,0,10,6,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255065 : Forces 13 101 13 [1,2,12,11,0,10,6,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349894 : Forces 13 101 14 [1,2,0,11,12,10,6,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349895 : Forces 13 101 14 [1,2,13,11,12,10,6,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349896 : Forces 13 101 14 [1,2,0,11,12,10,6,8,7,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step255066 : Forces 13 101 13 [1,2,0,11,12,10,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255067 : Forces 13 101 13 [1,2,0,11,0,10,6,8,7,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step167819 : Forces 13 101 12 [1,2,0,11,0,10,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step255064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255065⟩, True.intro⟩, step255066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167820 : Forces 13 101 12 [1,2,0,0,11,10,6,8,7,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step167821 : Forces 13 101 12 [1,2,0,0,0,10,6,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101964 : Forces 13 101 11 [1,2,0,0,0,10,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167818⟩, step167819⟩, step167820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101965 : Forces 13 101 11 [1,2,0,0,0,0,6,8,7,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51325 : Forces 13 101 10 [1,2,0,0,0,0,6,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step101960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101961⟩, step101962⟩, step101963⟩, step101964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22919 : Forces 13 101 9 [1,2,0,0,0,0,6,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51325
  decide +kernel

theorem step22920 : Forces 13 101 9 [1,2,0,0,0,0,6,0,7,8,4,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10651 : Forces 13 101 8 [1,2,0,0,0,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step22914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22915⟩, step22916⟩, step22917⟩, step22918⟩, True.intro⟩, step22919⟩, True.intro⟩, step22920⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
