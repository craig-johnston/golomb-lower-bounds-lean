import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83503 : Forces 13 101 10 [1,4,0,0,0,0,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step144475 : Forces 13 101 11 [1,4,9,0,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step222829 : Forces 13 101 12 [1,4,9,10,0,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step316310 : Forces 13 101 13 [1,4,9,10,11,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316311 : Forces 13 101 13 [1,4,9,10,11,12,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step316312 : Forces 13 101 13 [1,4,9,10,11,0,7,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step316313 : Forces 13 101 13 [1,4,9,10,11,0,7,0,3,12,6,2] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step222830 : Forces 13 101 12 [1,4,9,10,11,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316311⟩, True.intro⟩, step316312⟩, True.intro⟩, step316313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316314 : Forces 13 101 13 [1,4,9,10,0,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316315 : Forces 13 101 13 [1,4,9,10,12,11,7,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step316316 : Forces 13 101 13 [1,4,9,10,0,11,7,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step316317 : Forces 13 101 13 [1,4,9,10,0,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222831 : Forces 13 101 12 [1,4,9,10,0,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316315⟩, True.intro⟩, True.intro⟩, step316316⟩, True.intro⟩, step316317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222832 : Forces 13 101 12 [1,4,9,10,0,0,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222833 : Forces 13 101 12 [1,4,9,10,0,0,7,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step144476 : Forces 13 101 11 [1,4,9,10,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222830⟩, step222831⟩, True.intro⟩, step222832⟩, True.intro⟩, step222833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222834 : Forces 13 101 12 [1,4,9,0,10,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316318 : Forces 13 101 13 [1,4,9,11,10,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step440634 : Forces 13 101 16 [1,4,9,11,10,12,7,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440635 : Forces 13 101 16 [1,4,9,11,10,12,7,15,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step440636 : Forces 13 101 16 [1,4,9,11,10,12,7,0,3,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step423200 : Forces 13 101 15 [1,4,9,11,10,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440635⟩, True.intro⟩, step440636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385960 : Forces 13 101 14 [1,4,9,11,10,12,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423200
  decide +kernel

theorem step316319 : Forces 13 101 13 [1,4,9,11,10,12,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385960
  decide +kernel

theorem step447933 : Forces 13 101 17 [1,4,9,11,10,0,7,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447934 : Forces 13 101 17 [1,4,9,11,10,16,7,12,3,0,6,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step447935 : Forces 13 101 17 [1,4,9,11,10,0,7,12,3,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step440637 : Forces 13 101 16 [1,4,9,11,10,0,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423201 : Forces 13 101 15 [1,4,9,11,10,0,7,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440637
  decide +kernel

theorem step385961 : Forces 13 101 14 [1,4,9,11,10,0,7,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423201
  decide +kernel

theorem step316320 : Forces 13 101 13 [1,4,9,11,10,0,7,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385961
  decide +kernel

theorem step316321 : Forces 13 101 13 [1,4,9,11,10,0,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222835 : Forces 13 101 12 [1,4,9,11,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316319⟩, True.intro⟩, step316320⟩, True.intro⟩, step316321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316322 : Forces 13 101 13 [1,4,9,0,10,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316323 : Forces 13 101 13 [1,4,9,12,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step447936 : Forces 13 101 17 [1,4,9,0,10,11,7,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447937 : Forces 13 101 17 [1,4,9,16,10,11,7,12,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step447938 : Forces 13 101 17 [1,4,9,0,10,11,7,12,3,16,6,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step440638 : Forces 13 101 16 [1,4,9,0,10,11,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423202 : Forces 13 101 15 [1,4,9,0,10,11,7,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440638
  decide +kernel

theorem step385962 : Forces 13 101 14 [1,4,9,0,10,11,7,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423202
  decide +kernel

theorem step316324 : Forces 13 101 13 [1,4,9,0,10,11,7,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385962
  decide +kernel

theorem step316325 : Forces 13 101 13 [1,4,9,0,10,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222836 : Forces 13 101 12 [1,4,9,0,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316324⟩, True.intro⟩, step316325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222837 : Forces 13 101 12 [1,4,9,0,10,0,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222838 : Forces 13 101 12 [1,4,9,0,10,0,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144477 : Forces 13 101 11 [1,4,9,0,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222835⟩, True.intro⟩, step222836⟩, True.intro⟩, step222837⟩, True.intro⟩, step222838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222839 : Forces 13 101 12 [1,4,9,0,0,10,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316326 : Forces 13 101 13 [1,4,9,11,0,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440639 : Forces 13 101 16 [1,4,9,11,12,10,7,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440640 : Forces 13 101 16 [1,4,9,11,12,10,7,15,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step440641 : Forces 13 101 16 [1,4,9,11,12,10,7,0,3,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step423203 : Forces 13 101 15 [1,4,9,11,12,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440640⟩, True.intro⟩, step440641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385963 : Forces 13 101 14 [1,4,9,11,12,10,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423203
  decide +kernel

theorem step316327 : Forces 13 101 13 [1,4,9,11,12,10,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385963
  decide +kernel

theorem step447939 : Forces 13 101 17 [1,4,9,11,0,10,7,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step450765 : Forces 13 101 19 [1,4,9,11,16,10,7,12,3,0,6,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450766 : Forces 13 101 19 [1,4,9,11,16,10,7,12,3,18,6,2] [] Required := by
  refine collision 4 6 9 12 26 ?_
  decide +kernel

theorem step450147 : Forces 13 101 18 [1,4,9,11,16,10,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step450765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447940 : Forces 13 101 17 [1,4,9,11,16,10,7,12,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step450147
  decide +kernel

theorem step447941 : Forces 13 101 17 [1,4,9,11,0,10,7,12,3,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step440642 : Forces 13 101 16 [1,4,9,11,0,10,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423204 : Forces 13 101 15 [1,4,9,11,0,10,7,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440642
  decide +kernel

theorem step385964 : Forces 13 101 14 [1,4,9,11,0,10,7,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423204
  decide +kernel

theorem step316328 : Forces 13 101 13 [1,4,9,11,0,10,7,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385964
  decide +kernel

theorem step316329 : Forces 13 101 13 [1,4,9,11,0,10,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222840 : Forces 13 101 12 [1,4,9,11,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316327⟩, True.intro⟩, True.intro⟩, step316328⟩, True.intro⟩, step316329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316330 : Forces 13 101 13 [1,4,9,0,11,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316331 : Forces 13 101 13 [1,4,9,12,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step447942 : Forces 13 101 17 [1,4,9,0,11,10,7,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447943 : Forces 13 101 17 [1,4,9,16,11,10,7,12,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step447944 : Forces 13 101 17 [1,4,9,0,11,10,7,12,3,16,6,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step440643 : Forces 13 101 16 [1,4,9,0,11,10,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423205 : Forces 13 101 15 [1,4,9,0,11,10,7,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440643
  decide +kernel

theorem step385965 : Forces 13 101 14 [1,4,9,0,11,10,7,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423205
  decide +kernel

theorem step316332 : Forces 13 101 13 [1,4,9,0,11,10,7,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385965
  decide +kernel

theorem step316333 : Forces 13 101 13 [1,4,9,0,11,10,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step222841 : Forces 13 101 12 [1,4,9,0,11,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316332⟩, True.intro⟩, step316333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222842 : Forces 13 101 12 [1,4,9,0,0,10,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222843 : Forces 13 101 12 [1,4,9,0,0,10,7,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144478 : Forces 13 101 11 [1,4,9,0,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222840⟩, step222841⟩, True.intro⟩, True.intro⟩, step222842⟩, True.intro⟩, step222843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144479 : Forces 13 101 11 [1,4,9,0,0,0,7,10,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144480 : Forces 13 101 11 [1,4,9,0,0,0,7,0,3,10,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83504 : Forces 13 101 10 [1,4,9,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144476⟩, step144477⟩, step144478⟩, True.intro⟩, step144479⟩, True.intro⟩, step144480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144481 : Forces 13 101 11 [1,4,0,9,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step222844 : Forces 13 101 12 [1,4,10,9,0,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step316334 : Forces 13 101 13 [1,4,10,9,11,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316335 : Forces 13 101 13 [1,4,10,9,11,12,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step316336 : Forces 13 101 13 [1,4,10,9,11,0,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316337 : Forces 13 101 13 [1,4,10,9,11,0,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222845 : Forces 13 101 12 [1,4,10,9,11,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316335⟩, True.intro⟩, step316336⟩, True.intro⟩, step316337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316338 : Forces 13 101 13 [1,4,10,9,0,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316339 : Forces 13 101 13 [1,4,10,9,12,11,7,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step316340 : Forces 13 101 13 [1,4,10,9,0,11,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316341 : Forces 13 101 13 [1,4,10,9,0,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222846 : Forces 13 101 12 [1,4,10,9,0,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316339⟩, True.intro⟩, True.intro⟩, step316340⟩, True.intro⟩, step316341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222847 : Forces 13 101 12 [1,4,10,9,0,0,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222848 : Forces 13 101 12 [1,4,10,9,0,0,7,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step144482 : Forces 13 101 11 [1,4,10,9,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222845⟩, step222846⟩, True.intro⟩, step222847⟩, True.intro⟩, step222848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222849 : Forces 13 101 12 [1,4,0,9,10,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316342 : Forces 13 101 13 [1,4,11,9,10,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316343 : Forces 13 101 13 [1,4,11,9,10,12,7,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316344 : Forces 13 101 13 [1,4,11,9,10,0,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316345 : Forces 13 101 13 [1,4,11,9,10,0,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222850 : Forces 13 101 12 [1,4,11,9,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316343⟩, True.intro⟩, step316344⟩, True.intro⟩, step316345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316346 : Forces 13 101 13 [1,4,0,9,10,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316347 : Forces 13 101 13 [1,4,12,9,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step316348 : Forces 13 101 13 [1,4,0,9,10,11,7,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step316349 : Forces 13 101 13 [1,4,0,9,10,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222851 : Forces 13 101 12 [1,4,0,9,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316348⟩, True.intro⟩, step316349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316350 : Forces 13 101 13 [1,4,0,9,10,0,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316351 : Forces 13 101 13 [1,4,12,9,10,0,7,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step316352 : Forces 13 101 13 [1,4,0,9,10,12,7,11,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316353 : Forces 13 101 13 [1,4,0,9,10,0,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222852 : Forces 13 101 12 [1,4,0,9,10,0,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316351⟩, True.intro⟩, True.intro⟩, step316352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222853 : Forces 13 101 12 [1,4,0,9,10,0,7,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step144483 : Forces 13 101 11 [1,4,0,9,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222850⟩, True.intro⟩, True.intro⟩, step222851⟩, True.intro⟩, step222852⟩, True.intro⟩, step222853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222854 : Forces 13 101 12 [1,4,0,9,0,10,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step316354 : Forces 13 101 13 [1,4,11,9,0,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step385966 : Forces 13 101 14 [1,4,11,9,12,10,7,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385967 : Forces 13 101 14 [1,4,11,9,12,10,7,13,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step385968 : Forces 13 101 14 [1,4,11,9,12,10,7,0,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316355 : Forces 13 101 13 [1,4,11,9,12,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385967⟩, True.intro⟩, step385968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316356 : Forces 13 101 13 [1,4,11,9,0,10,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316357 : Forces 13 101 13 [1,4,11,9,0,10,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222855 : Forces 13 101 12 [1,4,11,9,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316355⟩, True.intro⟩, True.intro⟩, step316356⟩, True.intro⟩, step316357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316358 : Forces 13 101 13 [1,4,0,9,11,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316359 : Forces 13 101 13 [1,4,12,9,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385969 : Forces 13 101 14 [1,4,0,9,11,10,7,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385970 : Forces 13 101 14 [1,4,13,9,11,10,7,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step385971 : Forces 13 101 14 [1,4,0,9,11,10,7,12,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316360 : Forces 13 101 13 [1,4,0,9,11,10,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316361 : Forces 13 101 13 [1,4,0,9,11,10,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222856 : Forces 13 101 12 [1,4,0,9,11,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316360⟩, True.intro⟩, step316361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316362 : Forces 13 101 13 [1,4,0,9,0,10,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316363 : Forces 13 101 13 [1,4,12,9,0,10,7,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step316364 : Forces 13 101 13 [1,4,0,9,12,10,7,11,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step316365 : Forces 13 101 13 [1,4,0,9,0,10,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222857 : Forces 13 101 12 [1,4,0,9,0,10,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316363⟩, True.intro⟩, step316364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222858 : Forces 13 101 12 [1,4,0,9,0,10,7,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144484 : Forces 13 101 11 [1,4,0,9,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222855⟩, True.intro⟩, step222856⟩, True.intro⟩, True.intro⟩, step222857⟩, True.intro⟩, step222858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222859 : Forces 13 101 12 [1,4,0,9,0,0,7,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222860 : Forces 13 101 12 [1,4,11,9,0,0,7,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step222861 : Forces 13 101 12 [1,4,0,9,11,0,7,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step316366 : Forces 13 101 13 [1,4,0,9,0,11,7,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316367 : Forces 13 101 13 [1,4,12,9,0,11,7,10,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step423206 : Forces 13 101 15 [1,4,0,9,12,11,7,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423207 : Forces 13 101 15 [1,4,14,9,12,11,7,10,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step423208 : Forces 13 101 15 [1,4,0,9,12,11,7,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step385972 : Forces 13 101 14 [1,4,0,9,12,11,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316368 : Forces 13 101 13 [1,4,0,9,12,11,7,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385972
  decide +kernel

theorem step316369 : Forces 13 101 13 [1,4,0,9,0,11,7,10,3,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step222862 : Forces 13 101 12 [1,4,0,9,0,11,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316367⟩, True.intro⟩, step316368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222863 : Forces 13 101 12 [1,4,0,9,0,0,7,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step144485 : Forces 13 101 11 [1,4,0,9,0,0,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222860⟩, True.intro⟩, step222861⟩, step222862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144486 : Forces 13 101 11 [1,4,0,9,0,0,7,0,3,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step83505 : Forces 13 101 10 [1,4,0,9,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144482⟩, True.intro⟩, step144483⟩, step144484⟩, True.intro⟩, step144485⟩, True.intro⟩, step144486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144487 : Forces 13 101 11 [1,4,0,0,9,0,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222864 : Forces 13 101 12 [1,4,10,0,9,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316370 : Forces 13 101 13 [1,4,10,11,9,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316371 : Forces 13 101 13 [1,4,10,11,9,12,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step316372 : Forces 13 101 13 [1,4,10,11,9,0,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316373 : Forces 13 101 13 [1,4,10,11,9,0,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222865 : Forces 13 101 12 [1,4,10,11,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316371⟩, True.intro⟩, step316372⟩, True.intro⟩, step316373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316374 : Forces 13 101 13 [1,4,10,0,9,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316375 : Forces 13 101 13 [1,4,10,12,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316376 : Forces 13 101 13 [1,4,10,0,9,11,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316377 : Forces 13 101 13 [1,4,10,0,9,11,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222866 : Forces 13 101 12 [1,4,10,0,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316376⟩, True.intro⟩, step316377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222867 : Forces 13 101 12 [1,4,10,0,9,0,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222868 : Forces 13 101 12 [1,4,10,0,9,0,7,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144488 : Forces 13 101 11 [1,4,10,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222865⟩, True.intro⟩, step222866⟩, True.intro⟩, step222867⟩, True.intro⟩, step222868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222869 : Forces 13 101 12 [1,4,0,10,9,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316378 : Forces 13 101 13 [1,4,11,10,9,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316379 : Forces 13 101 13 [1,4,11,10,9,12,7,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316380 : Forces 13 101 13 [1,4,11,10,9,0,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316381 : Forces 13 101 13 [1,4,11,10,9,0,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step222870 : Forces 13 101 12 [1,4,11,10,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316379⟩, True.intro⟩, step316380⟩, True.intro⟩, step316381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316382 : Forces 13 101 13 [1,4,0,10,9,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316383 : Forces 13 101 13 [1,4,12,10,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316384 : Forces 13 101 13 [1,4,0,10,9,11,7,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step316385 : Forces 13 101 13 [1,4,0,10,9,11,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222871 : Forces 13 101 12 [1,4,0,10,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316384⟩, True.intro⟩, step316385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316386 : Forces 13 101 13 [1,4,0,10,9,0,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385973 : Forces 13 101 14 [1,4,12,10,9,0,7,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step385974 : Forces 13 101 14 [1,4,12,10,9,13,7,11,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step385975 : Forces 13 101 14 [1,4,12,10,9,0,7,11,3,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step316387 : Forces 13 101 13 [1,4,12,10,9,0,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316388 : Forces 13 101 13 [1,4,0,10,9,12,7,11,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step316389 : Forces 13 101 13 [1,4,0,10,9,0,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222872 : Forces 13 101 12 [1,4,0,10,9,0,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316387⟩, True.intro⟩, True.intro⟩, step316388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222873 : Forces 13 101 12 [1,4,0,10,9,0,7,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step144489 : Forces 13 101 11 [1,4,0,10,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222870⟩, True.intro⟩, True.intro⟩, step222871⟩, True.intro⟩, step222872⟩, True.intro⟩, step222873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222874 : Forces 13 101 12 [1,4,0,0,9,10,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316390 : Forces 13 101 13 [1,4,11,0,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step385976 : Forces 13 101 14 [1,4,11,12,9,10,7,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385977 : Forces 13 101 14 [1,4,11,12,9,10,7,13,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step385978 : Forces 13 101 14 [1,4,11,12,9,10,7,0,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316391 : Forces 13 101 13 [1,4,11,12,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385977⟩, True.intro⟩, step385978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316392 : Forces 13 101 13 [1,4,11,0,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316393 : Forces 13 101 13 [1,4,11,0,9,10,7,0,3,12,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222875 : Forces 13 101 12 [1,4,11,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316392⟩, True.intro⟩, step316393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316394 : Forces 13 101 13 [1,4,0,11,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316395 : Forces 13 101 13 [1,4,12,11,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step316396 : Forces 13 101 13 [1,4,0,11,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316397 : Forces 13 101 13 [1,4,0,11,9,10,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222876 : Forces 13 101 12 [1,4,0,11,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316396⟩, True.intro⟩, step316397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316398 : Forces 13 101 13 [1,4,0,0,9,10,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316399 : Forces 13 101 13 [1,4,12,0,9,10,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step316400 : Forces 13 101 13 [1,4,0,12,9,10,7,11,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step316401 : Forces 13 101 13 [1,4,0,0,9,10,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222877 : Forces 13 101 12 [1,4,0,0,9,10,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316399⟩, step316400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222878 : Forces 13 101 12 [1,4,0,0,9,10,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step144490 : Forces 13 101 11 [1,4,0,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222875⟩, step222876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222877⟩, True.intro⟩, step222878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222879 : Forces 13 101 12 [1,4,0,0,9,0,7,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step316402 : Forces 13 101 13 [1,4,11,0,9,0,7,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step423209 : Forces 13 101 15 [1,4,11,12,9,0,7,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423210 : Forces 13 101 15 [1,4,11,12,9,14,7,10,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423211 : Forces 13 101 15 [1,4,11,12,9,0,7,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step385979 : Forces 13 101 14 [1,4,11,12,9,0,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316403 : Forces 13 101 13 [1,4,11,12,9,0,7,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385979
  decide +kernel

theorem step423212 : Forces 13 101 15 [1,4,11,0,9,12,7,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423213 : Forces 13 101 15 [1,4,11,14,9,12,7,10,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step423214 : Forces 13 101 15 [1,4,11,0,9,12,7,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step385980 : Forces 13 101 14 [1,4,11,0,9,12,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316404 : Forces 13 101 13 [1,4,11,0,9,12,7,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385980
  decide +kernel

theorem step316405 : Forces 13 101 13 [1,4,11,0,9,0,7,10,3,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step222880 : Forces 13 101 12 [1,4,11,0,9,0,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316403⟩, True.intro⟩, step316404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222881 : Forces 13 101 12 [1,4,0,11,9,0,7,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step222882 : Forces 13 101 12 [1,4,0,0,9,11,7,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step222883 : Forces 13 101 12 [1,4,0,0,9,0,7,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step144491 : Forces 13 101 11 [1,4,0,0,9,0,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222880⟩, step222881⟩, True.intro⟩, step222882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144492 : Forces 13 101 11 [1,4,0,0,9,0,7,0,3,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83506 : Forces 13 101 10 [1,4,0,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144488⟩, step144489⟩, True.intro⟩, step144490⟩, True.intro⟩, step144491⟩, True.intro⟩, step144492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144493 : Forces 13 101 11 [1,4,0,0,0,9,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step222884 : Forces 13 101 12 [1,4,10,0,0,9,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316406 : Forces 13 101 13 [1,4,10,11,0,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316407 : Forces 13 101 13 [1,4,10,11,12,9,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step316408 : Forces 13 101 13 [1,4,10,11,0,9,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316409 : Forces 13 101 13 [1,4,10,11,0,9,7,0,3,12,6,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step222885 : Forces 13 101 12 [1,4,10,11,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316407⟩, True.intro⟩, True.intro⟩, step316408⟩, True.intro⟩, step316409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316410 : Forces 13 101 13 [1,4,10,0,11,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316411 : Forces 13 101 13 [1,4,10,12,11,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316412 : Forces 13 101 13 [1,4,10,0,11,9,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316413 : Forces 13 101 13 [1,4,10,0,11,9,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222886 : Forces 13 101 12 [1,4,10,0,11,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316412⟩, True.intro⟩, step316413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222887 : Forces 13 101 12 [1,4,10,0,0,9,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222888 : Forces 13 101 12 [1,4,10,0,0,9,7,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144494 : Forces 13 101 11 [1,4,10,0,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222885⟩, step222886⟩, True.intro⟩, True.intro⟩, step222887⟩, True.intro⟩, step222888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222889 : Forces 13 101 12 [1,4,0,10,0,9,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222890 : Forces 13 101 12 [1,4,11,10,0,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316414 : Forces 13 101 13 [1,4,0,10,11,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316415 : Forces 13 101 13 [1,4,12,10,11,9,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step385981 : Forces 13 101 14 [1,4,0,10,11,9,7,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385982 : Forces 13 101 14 [1,4,13,10,11,9,7,12,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step385983 : Forces 13 101 14 [1,4,0,10,11,9,7,12,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316416 : Forces 13 101 13 [1,4,0,10,11,9,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316417 : Forces 13 101 13 [1,4,0,10,11,9,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222891 : Forces 13 101 12 [1,4,0,10,11,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316416⟩, True.intro⟩, step316417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316418 : Forces 13 101 13 [1,4,0,10,0,9,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316419 : Forces 13 101 13 [1,4,12,10,0,9,7,11,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step316420 : Forces 13 101 13 [1,4,0,10,12,9,7,11,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step316421 : Forces 13 101 13 [1,4,0,10,0,9,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222892 : Forces 13 101 12 [1,4,0,10,0,9,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316419⟩, True.intro⟩, step316420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316422 : Forces 13 101 13 [1,4,0,10,0,9,7,0,3,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step316423 : Forces 13 101 13 [1,4,12,10,0,9,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step316424 : Forces 13 101 13 [1,4,0,10,12,9,7,0,3,11,6,2] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step316425 : Forces 13 101 13 [1,4,0,10,0,9,7,12,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step222893 : Forces 13 101 12 [1,4,0,10,0,9,7,0,3,11,6,2] [] Required := by
  refine splitGap ?_ step316422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316423⟩, True.intro⟩, step316424⟩, True.intro⟩, True.intro⟩, step316425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144495 : Forces 13 101 11 [1,4,0,10,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222890⟩, True.intro⟩, step222891⟩, True.intro⟩, True.intro⟩, step222892⟩, True.intro⟩, step222893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222894 : Forces 13 101 12 [1,4,0,0,10,9,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222895 : Forces 13 101 12 [1,4,11,0,10,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316426 : Forces 13 101 13 [1,4,0,11,10,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316427 : Forces 13 101 13 [1,4,12,11,10,9,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316428 : Forces 13 101 13 [1,4,0,11,10,9,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316429 : Forces 13 101 13 [1,4,0,11,10,9,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step222896 : Forces 13 101 12 [1,4,0,11,10,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316428⟩, True.intro⟩, step316429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316430 : Forces 13 101 13 [1,4,0,0,10,9,7,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316431 : Forces 13 101 13 [1,4,12,0,10,9,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step385984 : Forces 13 101 14 [1,4,0,12,10,9,7,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385985 : Forces 13 101 14 [1,4,13,12,10,9,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step385986 : Forces 13 101 14 [1,4,0,12,10,9,7,11,3,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step316432 : Forces 13 101 13 [1,4,0,12,10,9,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316433 : Forces 13 101 13 [1,4,0,0,10,9,7,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222897 : Forces 13 101 12 [1,4,0,0,10,9,7,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316431⟩, step316432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222898 : Forces 13 101 12 [1,4,0,0,10,9,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step144496 : Forces 13 101 11 [1,4,0,0,10,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222895⟩, step222896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222897⟩, True.intro⟩, step222898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222899 : Forces 13 101 12 [1,4,0,0,0,9,7,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step222900 : Forces 13 101 12 [1,4,11,0,0,9,7,10,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316434 : Forces 13 101 13 [1,4,0,11,0,9,7,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316435 : Forces 13 101 13 [1,4,12,11,0,9,7,10,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step423215 : Forces 13 101 15 [1,4,0,11,12,9,7,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423216 : Forces 13 101 15 [1,4,14,11,12,9,7,10,3,0,6,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step423217 : Forces 13 101 15 [1,4,0,11,12,9,7,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step385987 : Forces 13 101 14 [1,4,0,11,12,9,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316436 : Forces 13 101 13 [1,4,0,11,12,9,7,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385987
  decide +kernel

theorem step316437 : Forces 13 101 13 [1,4,0,11,0,9,7,10,3,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step222901 : Forces 13 101 12 [1,4,0,11,0,9,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316435⟩, True.intro⟩, step316436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222902 : Forces 13 101 12 [1,4,0,0,11,9,7,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step222903 : Forces 13 101 12 [1,4,0,0,0,9,7,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step144497 : Forces 13 101 11 [1,4,0,0,0,9,7,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222900⟩, step222901⟩, step222902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144498 : Forces 13 101 11 [1,4,0,0,0,9,7,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83507 : Forces 13 101 10 [1,4,0,0,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144494⟩, step144495⟩, step144496⟩, True.intro⟩, True.intro⟩, step144497⟩, True.intro⟩, step144498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144499 : Forces 13 101 11 [1,4,0,0,0,0,7,9,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step144500 : Forces 13 101 11 [1,4,10,0,0,0,7,9,3,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x54a5246962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step222904 : Forces 13 101 12 [1,4,0,10,0,0,7,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222905 : Forces 13 101 12 [1,4,11,10,0,0,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step385988 : Forces 13 101 14 [1,4,0,10,11,0,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step423218 : Forces 13 101 15 [1,4,13,10,11,0,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423219 : Forces 13 101 15 [1,4,13,10,11,14,7,9,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423220 : Forces 13 101 15 [1,4,13,10,11,0,7,9,3,14,6,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step385989 : Forces 13 101 14 [1,4,13,10,11,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423221 : Forces 13 101 15 [1,4,0,10,11,13,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423222 : Forces 13 101 15 [1,4,14,10,11,13,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423223 : Forces 13 101 15 [1,4,0,10,11,13,7,9,3,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step385990 : Forces 13 101 14 [1,4,0,10,11,13,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385991 : Forces 13 101 14 [1,4,0,10,11,0,7,9,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316438 : Forces 13 101 13 [1,4,0,10,11,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385989⟩, True.intro⟩, True.intro⟩, step385990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222906 : Forces 13 101 12 [1,4,0,10,11,0,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316438
  decide +kernel

theorem step385992 : Forces 13 101 14 [1,4,0,10,0,11,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385993 : Forces 13 101 14 [1,4,13,10,0,11,7,9,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step423224 : Forces 13 101 15 [1,4,0,10,13,11,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423225 : Forces 13 101 15 [1,4,14,10,13,11,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423226 : Forces 13 101 15 [1,4,0,10,13,11,7,9,3,14,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step385994 : Forces 13 101 14 [1,4,0,10,13,11,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385995 : Forces 13 101 14 [1,4,0,10,0,11,7,9,3,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step316439 : Forces 13 101 13 [1,4,0,10,0,11,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385993⟩, True.intro⟩, step385994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222907 : Forces 13 101 12 [1,4,0,10,0,11,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316439
  decide +kernel

theorem step222908 : Forces 13 101 12 [1,4,0,10,0,0,7,9,3,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step144501 : Forces 13 101 11 [1,4,0,10,0,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222905⟩, True.intro⟩, step222906⟩, step222907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222909 : Forces 13 101 12 [1,4,0,0,10,0,7,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step222910 : Forces 13 101 12 [1,4,11,0,10,0,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step385996 : Forces 13 101 14 [1,4,0,11,10,0,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step423227 : Forces 13 101 15 [1,4,13,11,10,0,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423228 : Forces 13 101 15 [1,4,13,11,10,14,7,9,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423229 : Forces 13 101 15 [1,4,13,11,10,0,7,9,3,14,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step385997 : Forces 13 101 14 [1,4,13,11,10,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423230 : Forces 13 101 15 [1,4,0,11,10,13,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423231 : Forces 13 101 15 [1,4,14,11,10,13,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423232 : Forces 13 101 15 [1,4,0,11,10,13,7,9,3,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step385998 : Forces 13 101 14 [1,4,0,11,10,13,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385999 : Forces 13 101 14 [1,4,0,11,10,0,7,9,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316440 : Forces 13 101 13 [1,4,0,11,10,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385997⟩, True.intro⟩, True.intro⟩, step385998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222911 : Forces 13 101 12 [1,4,0,11,10,0,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316440
  decide +kernel

theorem step386000 : Forces 13 101 14 [1,4,0,0,10,11,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step386001 : Forces 13 101 14 [1,4,13,0,10,11,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step423233 : Forces 13 101 15 [1,4,0,13,10,11,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423234 : Forces 13 101 15 [1,4,14,13,10,11,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423235 : Forces 13 101 15 [1,4,0,13,10,11,7,9,3,14,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step386002 : Forces 13 101 14 [1,4,0,13,10,11,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386003 : Forces 13 101 14 [1,4,0,0,10,11,7,9,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316441 : Forces 13 101 13 [1,4,0,0,10,11,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step386000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386001⟩, step386002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222912 : Forces 13 101 12 [1,4,0,0,10,11,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316441
  decide +kernel

theorem step222913 : Forces 13 101 12 [1,4,0,0,10,0,7,9,3,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step144502 : Forces 13 101 11 [1,4,0,0,10,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222910⟩, step222911⟩, True.intro⟩, step222912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222914 : Forces 13 101 12 [1,4,0,0,0,10,7,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step222915 : Forces 13 101 12 [1,4,11,0,0,10,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step386004 : Forces 13 101 14 [1,4,0,11,0,10,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386005 : Forces 13 101 14 [1,4,13,11,0,10,7,9,3,0,6,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step423236 : Forces 13 101 15 [1,4,0,11,13,10,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423237 : Forces 13 101 15 [1,4,14,11,13,10,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423238 : Forces 13 101 15 [1,4,0,11,13,10,7,9,3,14,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step386006 : Forces 13 101 14 [1,4,0,11,13,10,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386007 : Forces 13 101 14 [1,4,0,11,0,10,7,9,3,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step316442 : Forces 13 101 13 [1,4,0,11,0,10,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step386004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386005⟩, True.intro⟩, step386006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222916 : Forces 13 101 12 [1,4,0,11,0,10,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316442
  decide +kernel

theorem step386008 : Forces 13 101 14 [1,4,0,0,11,10,7,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step386009 : Forces 13 101 14 [1,4,13,0,11,10,7,9,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step423239 : Forces 13 101 15 [1,4,0,13,11,10,7,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423240 : Forces 13 101 15 [1,4,14,13,11,10,7,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423241 : Forces 13 101 15 [1,4,0,13,11,10,7,9,3,14,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step386010 : Forces 13 101 14 [1,4,0,13,11,10,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386011 : Forces 13 101 14 [1,4,0,0,11,10,7,9,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316443 : Forces 13 101 13 [1,4,0,0,11,10,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step386008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386009⟩, step386010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222917 : Forces 13 101 12 [1,4,0,0,11,10,7,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316443
  decide +kernel

theorem step222918 : Forces 13 101 12 [1,4,0,0,0,10,7,9,3,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step144503 : Forces 13 101 11 [1,4,0,0,0,10,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222915⟩, step222916⟩, step222917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144504 : Forces 13 101 11 [1,4,0,0,0,0,7,9,3,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step83508 : Forces 13 101 10 [1,4,0,0,0,0,7,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step144499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144500⟩, step144501⟩, step144502⟩, step144503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83509 : Forces 13 101 10 [1,4,0,0,0,0,7,0,3,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40094 : Forces 13 101 9 [1,4,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83504⟩, step83505⟩, step83506⟩, step83507⟩, True.intro⟩, step83508⟩, True.intro⟩, step83509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18049 : Forces 13 101 8 [1,4,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40094
  decide +kernel

end Pure13L101
