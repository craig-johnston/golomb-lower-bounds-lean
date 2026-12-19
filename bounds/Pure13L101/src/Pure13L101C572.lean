import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62957 : Forces 13 101 10 [1,3,0,0,0,0,8,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step62958 : Forces 13 101 10 [1,3,9,0,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step116670 : Forces 13 101 11 [1,3,0,9,0,0,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116671 : Forces 13 101 11 [1,3,10,9,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x64b52499283913c62902946),(1,p 0x325a924c941c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step186264 : Forces 13 101 12 [1,3,0,9,10,0,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186265 : Forces 13 101 12 [1,3,11,9,10,0,8,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step186266 : Forces 13 101 12 [1,3,0,9,10,11,8,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step186267 : Forces 13 101 12 [1,3,0,9,10,0,8,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186268 : Forces 13 101 12 [1,3,0,9,10,0,8,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step116672 : Forces 13 101 11 [1,3,0,9,10,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186265⟩, True.intro⟩, True.intro⟩, step186266⟩, True.intro⟩, step186267⟩, True.intro⟩, step186268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186269 : Forces 13 101 12 [1,3,0,9,0,10,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step274748 : Forces 13 101 13 [1,3,11,9,0,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step360886 : Forces 13 101 14 [1,3,11,9,12,10,8,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360887 : Forces 13 101 14 [1,3,11,9,12,10,8,13,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step360888 : Forces 13 101 14 [1,3,11,9,12,10,8,0,6,13,2,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step274749 : Forces 13 101 13 [1,3,11,9,12,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step360886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360887⟩, True.intro⟩, step360888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274750 : Forces 13 101 13 [1,3,11,9,0,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274751 : Forces 13 101 13 [1,3,11,9,0,10,8,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186270 : Forces 13 101 12 [1,3,11,9,0,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274749⟩, True.intro⟩, True.intro⟩, step274750⟩, True.intro⟩, step274751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274752 : Forces 13 101 13 [1,3,0,9,11,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274753 : Forces 13 101 13 [1,3,12,9,11,10,8,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step274754 : Forces 13 101 13 [1,3,0,9,11,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274755 : Forces 13 101 13 [1,3,0,9,11,10,8,0,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step186271 : Forces 13 101 12 [1,3,0,9,11,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274754⟩, True.intro⟩, step274755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274756 : Forces 13 101 13 [1,3,0,9,0,10,8,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274757 : Forces 13 101 13 [1,3,12,9,0,10,8,11,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360889 : Forces 13 101 14 [1,3,0,9,12,10,8,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360890 : Forces 13 101 14 [1,3,13,9,12,10,8,11,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360891 : Forces 13 101 14 [1,3,0,9,12,10,8,11,6,13,2,5] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step274758 : Forces 13 101 13 [1,3,0,9,12,10,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274759 : Forces 13 101 13 [1,3,0,9,0,10,8,11,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186272 : Forces 13 101 12 [1,3,0,9,0,10,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274757⟩, True.intro⟩, step274758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186273 : Forces 13 101 12 [1,3,0,9,0,10,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116673 : Forces 13 101 11 [1,3,0,9,0,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186270⟩, True.intro⟩, step186271⟩, True.intro⟩, True.intro⟩, step186272⟩, True.intro⟩, step186273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186274 : Forces 13 101 12 [1,3,0,9,0,0,8,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186275 : Forces 13 101 12 [1,3,11,9,0,0,8,10,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step274760 : Forces 13 101 13 [1,3,0,9,11,0,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274761 : Forces 13 101 13 [1,3,12,9,11,0,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274762 : Forces 13 101 13 [1,3,0,9,11,12,8,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274763 : Forces 13 101 13 [1,3,0,9,11,0,8,10,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step186276 : Forces 13 101 12 [1,3,0,9,11,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274761⟩, True.intro⟩, True.intro⟩, step274762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274764 : Forces 13 101 13 [1,3,0,9,0,11,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274765 : Forces 13 101 13 [1,3,12,9,0,11,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360892 : Forces 13 101 14 [1,3,0,9,12,11,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360893 : Forces 13 101 14 [1,3,13,9,12,11,8,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360894 : Forces 13 101 14 [1,3,0,9,12,11,8,10,6,13,2,5] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step274766 : Forces 13 101 13 [1,3,0,9,12,11,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274767 : Forces 13 101 13 [1,3,0,9,0,11,8,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186277 : Forces 13 101 12 [1,3,0,9,0,11,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274765⟩, True.intro⟩, step274766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186278 : Forces 13 101 12 [1,3,0,9,0,0,8,10,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116674 : Forces 13 101 11 [1,3,0,9,0,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186275⟩, True.intro⟩, step186276⟩, step186277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116675 : Forces 13 101 11 [1,3,0,9,0,0,8,0,6,10,2,5] [] Required := by
  refine priced 10 [(1,p 0x5c941c89e314824418820c2),(1,p 0x4c841c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step62959 : Forces 13 101 10 [1,3,0,9,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116671⟩, True.intro⟩, step116672⟩, step116673⟩, True.intro⟩, step116674⟩, True.intro⟩, step116675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116676 : Forces 13 101 11 [1,3,0,0,9,0,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186279 : Forces 13 101 12 [1,3,10,0,9,0,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186280 : Forces 13 101 12 [1,3,10,11,9,0,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step274768 : Forces 13 101 13 [1,3,10,0,9,11,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274769 : Forces 13 101 13 [1,3,10,12,9,11,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step274770 : Forces 13 101 13 [1,3,10,0,9,11,8,12,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274771 : Forces 13 101 13 [1,3,10,0,9,11,8,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186281 : Forces 13 101 12 [1,3,10,0,9,11,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274770⟩, True.intro⟩, step274771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274772 : Forces 13 101 13 [1,3,10,0,9,0,8,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step274773 : Forces 13 101 13 [1,3,10,12,9,0,8,11,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step434723 : Forces 13 101 16 [1,3,10,0,9,12,8,11,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434724 : Forces 13 101 16 [1,3,10,15,9,12,8,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step434725 : Forces 13 101 16 [1,3,10,0,9,12,8,11,6,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409807 : Forces 13 101 15 [1,3,10,0,9,12,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step434723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360895 : Forces 13 101 14 [1,3,10,0,9,12,8,11,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409807
  decide +kernel

theorem step274774 : Forces 13 101 13 [1,3,10,0,9,12,8,11,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360895
  decide +kernel

theorem step274775 : Forces 13 101 13 [1,3,10,0,9,0,8,11,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186282 : Forces 13 101 12 [1,3,10,0,9,0,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274773⟩, True.intro⟩, step274774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186283 : Forces 13 101 12 [1,3,10,0,9,0,8,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116677 : Forces 13 101 11 [1,3,10,0,9,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186280⟩, True.intro⟩, step186281⟩, True.intro⟩, step186282⟩, True.intro⟩, step186283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186284 : Forces 13 101 12 [1,3,0,10,9,0,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186285 : Forces 13 101 12 [1,3,11,10,9,0,8,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step186286 : Forces 13 101 12 [1,3,0,10,9,11,8,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step186287 : Forces 13 101 12 [1,3,0,10,9,0,8,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186288 : Forces 13 101 12 [1,3,0,10,9,0,8,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step116678 : Forces 13 101 11 [1,3,0,10,9,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186285⟩, True.intro⟩, True.intro⟩, step186286⟩, True.intro⟩, step186287⟩, True.intro⟩, step186288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186289 : Forces 13 101 12 [1,3,0,0,9,10,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274776 : Forces 13 101 13 [1,3,11,0,9,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274777 : Forces 13 101 13 [1,3,11,12,9,10,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274778 : Forces 13 101 13 [1,3,11,0,9,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274779 : Forces 13 101 13 [1,3,11,0,9,10,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186290 : Forces 13 101 12 [1,3,11,0,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274778⟩, True.intro⟩, step274779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274780 : Forces 13 101 13 [1,3,0,11,9,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274781 : Forces 13 101 13 [1,3,12,11,9,10,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274782 : Forces 13 101 13 [1,3,0,11,9,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274783 : Forces 13 101 13 [1,3,0,11,9,10,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186291 : Forces 13 101 12 [1,3,0,11,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274782⟩, True.intro⟩, step274783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186292 : Forces 13 101 12 [1,3,0,0,9,10,8,11,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186293 : Forces 13 101 12 [1,3,0,0,9,10,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116679 : Forces 13 101 11 [1,3,0,0,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186290⟩, step186291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186292⟩, True.intro⟩, step186293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186294 : Forces 13 101 12 [1,3,0,0,9,0,8,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step274784 : Forces 13 101 13 [1,3,11,0,9,0,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step360896 : Forces 13 101 14 [1,3,11,12,9,0,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360897 : Forces 13 101 14 [1,3,11,12,9,13,8,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step360898 : Forces 13 101 14 [1,3,11,12,9,0,8,10,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274785 : Forces 13 101 13 [1,3,11,12,9,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360899 : Forces 13 101 14 [1,3,11,0,9,12,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360900 : Forces 13 101 14 [1,3,11,13,9,12,8,10,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360901 : Forces 13 101 14 [1,3,11,0,9,12,8,10,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274786 : Forces 13 101 13 [1,3,11,0,9,12,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274787 : Forces 13 101 13 [1,3,11,0,9,0,8,10,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186295 : Forces 13 101 12 [1,3,11,0,9,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274785⟩, True.intro⟩, step274786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274788 : Forces 13 101 13 [1,3,0,11,9,0,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274789 : Forces 13 101 13 [1,3,12,11,9,0,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274790 : Forces 13 101 13 [1,3,0,11,9,12,8,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274791 : Forces 13 101 13 [1,3,0,11,9,0,8,10,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step186296 : Forces 13 101 12 [1,3,0,11,9,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274789⟩, True.intro⟩, True.intro⟩, step274790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274792 : Forces 13 101 13 [1,3,0,0,9,11,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274793 : Forces 13 101 13 [1,3,12,0,9,11,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360902 : Forces 13 101 14 [1,3,0,12,9,11,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360903 : Forces 13 101 14 [1,3,13,12,9,11,8,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360904 : Forces 13 101 14 [1,3,0,12,9,11,8,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274794 : Forces 13 101 13 [1,3,0,12,9,11,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274795 : Forces 13 101 13 [1,3,0,0,9,11,8,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186297 : Forces 13 101 12 [1,3,0,0,9,11,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274793⟩, step274794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186298 : Forces 13 101 12 [1,3,0,0,9,0,8,10,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116680 : Forces 13 101 11 [1,3,0,0,9,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186295⟩, step186296⟩, True.intro⟩, step186297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116681 : Forces 13 101 11 [1,3,0,0,9,0,8,0,6,10,2,5] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step62960 : Forces 13 101 10 [1,3,0,0,9,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116677⟩, step116678⟩, True.intro⟩, step116679⟩, True.intro⟩, step116680⟩, True.intro⟩, step116681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116682 : Forces 13 101 11 [1,3,0,0,0,9,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step186299 : Forces 13 101 12 [1,3,10,0,0,9,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step274796 : Forces 13 101 13 [1,3,10,11,0,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step274797 : Forces 13 101 13 [1,3,10,11,12,9,8,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step274798 : Forces 13 101 13 [1,3,10,11,0,9,8,12,6,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x192d491e2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step274799 : Forces 13 101 13 [1,3,10,11,0,9,8,0,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186300 : Forces 13 101 12 [1,3,10,11,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274797⟩, True.intro⟩, True.intro⟩, step274798⟩, True.intro⟩, step274799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274800 : Forces 13 101 13 [1,3,10,0,11,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434726 : Forces 13 101 16 [1,3,10,12,11,9,8,0,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434727 : Forces 13 101 16 [1,3,10,12,11,9,8,15,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step434728 : Forces 13 101 16 [1,3,10,12,11,9,8,0,6,15,2,5] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step409808 : Forces 13 101 15 [1,3,10,12,11,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step434726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434727⟩, True.intro⟩, step434728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360905 : Forces 13 101 14 [1,3,10,12,11,9,8,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409808
  decide +kernel

theorem step274801 : Forces 13 101 13 [1,3,10,12,11,9,8,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360905
  decide +kernel

theorem step274802 : Forces 13 101 13 [1,3,10,0,11,9,8,12,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274803 : Forces 13 101 13 [1,3,10,0,11,9,8,0,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186301 : Forces 13 101 12 [1,3,10,0,11,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274802⟩, True.intro⟩, step274803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186302 : Forces 13 101 12 [1,3,10,0,0,9,8,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186303 : Forces 13 101 12 [1,3,10,0,0,9,8,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116683 : Forces 13 101 11 [1,3,10,0,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186300⟩, step186301⟩, True.intro⟩, True.intro⟩, step186302⟩, True.intro⟩, step186303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186304 : Forces 13 101 12 [1,3,0,10,0,9,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step274804 : Forces 13 101 13 [1,3,11,10,0,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step274805 : Forces 13 101 13 [1,3,11,10,12,9,8,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360906 : Forces 13 101 14 [1,3,11,10,0,9,8,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445375 : Forces 13 101 17 [1,3,11,10,13,9,8,12,6,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step445376 : Forces 13 101 17 [1,3,11,10,13,9,8,12,6,16,2,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step434729 : Forces 13 101 16 [1,3,11,10,13,9,8,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step445375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409809 : Forces 13 101 15 [1,3,11,10,13,9,8,12,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step434729
  decide +kernel

theorem step360907 : Forces 13 101 14 [1,3,11,10,13,9,8,12,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step409809
  decide +kernel

theorem step360908 : Forces 13 101 14 [1,3,11,10,0,9,8,12,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274806 : Forces 13 101 13 [1,3,11,10,0,9,8,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step360906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274807 : Forces 13 101 13 [1,3,11,10,0,9,8,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186305 : Forces 13 101 12 [1,3,11,10,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274805⟩, True.intro⟩, True.intro⟩, step274806⟩, True.intro⟩, step274807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274808 : Forces 13 101 13 [1,3,0,10,11,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step360909 : Forces 13 101 14 [1,3,12,10,11,9,8,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360910 : Forces 13 101 14 [1,3,12,10,11,9,8,13,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step360911 : Forces 13 101 14 [1,3,12,10,11,9,8,0,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274809 : Forces 13 101 13 [1,3,12,10,11,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step360909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360910⟩, True.intro⟩, step360911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274810 : Forces 13 101 13 [1,3,0,10,11,9,8,12,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274811 : Forces 13 101 13 [1,3,0,10,11,9,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step186306 : Forces 13 101 12 [1,3,0,10,11,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274810⟩, True.intro⟩, step274811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186307 : Forces 13 101 12 [1,3,0,10,0,9,8,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186308 : Forces 13 101 12 [1,3,0,10,0,9,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step116684 : Forces 13 101 11 [1,3,0,10,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186305⟩, True.intro⟩, step186306⟩, True.intro⟩, True.intro⟩, step186307⟩, True.intro⟩, step186308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186309 : Forces 13 101 12 [1,3,0,0,10,9,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274812 : Forces 13 101 13 [1,3,11,0,10,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274813 : Forces 13 101 13 [1,3,11,12,10,9,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step360912 : Forces 13 101 14 [1,3,11,0,10,9,8,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360913 : Forces 13 101 14 [1,3,11,13,10,9,8,12,6,0,2,5] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step360914 : Forces 13 101 14 [1,3,11,0,10,9,8,12,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274814 : Forces 13 101 13 [1,3,11,0,10,9,8,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step360912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274815 : Forces 13 101 13 [1,3,11,0,10,9,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186310 : Forces 13 101 12 [1,3,11,0,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274814⟩, True.intro⟩, step274815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274816 : Forces 13 101 13 [1,3,0,11,10,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274817 : Forces 13 101 13 [1,3,12,11,10,9,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step360915 : Forces 13 101 14 [1,3,0,11,10,9,8,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360916 : Forces 13 101 14 [1,3,13,11,10,9,8,12,6,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360917 : Forces 13 101 14 [1,3,0,11,10,9,8,12,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274818 : Forces 13 101 13 [1,3,0,11,10,9,8,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step360915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274819 : Forces 13 101 13 [1,3,0,11,10,9,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186311 : Forces 13 101 12 [1,3,0,11,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274818⟩, True.intro⟩, step274819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186312 : Forces 13 101 12 [1,3,0,0,10,9,8,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186313 : Forces 13 101 12 [1,3,0,0,10,9,8,0,6,11,2,5] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step116685 : Forces 13 101 11 [1,3,0,0,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186310⟩, step186311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186312⟩, True.intro⟩, step186313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186314 : Forces 13 101 12 [1,3,0,0,0,9,8,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step274820 : Forces 13 101 13 [1,3,11,0,0,9,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step274821 : Forces 13 101 13 [1,3,11,12,0,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step360918 : Forces 13 101 14 [1,3,11,0,12,9,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360919 : Forces 13 101 14 [1,3,11,13,12,9,8,10,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step360920 : Forces 13 101 14 [1,3,11,0,12,9,8,10,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274822 : Forces 13 101 13 [1,3,11,0,12,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274823 : Forces 13 101 13 [1,3,11,0,0,9,8,10,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186315 : Forces 13 101 12 [1,3,11,0,0,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274821⟩, step274822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274824 : Forces 13 101 13 [1,3,0,11,0,9,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274825 : Forces 13 101 13 [1,3,12,11,0,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360921 : Forces 13 101 14 [1,3,0,11,12,9,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360922 : Forces 13 101 14 [1,3,13,11,12,9,8,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360923 : Forces 13 101 14 [1,3,0,11,12,9,8,10,6,13,2,5] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step274826 : Forces 13 101 13 [1,3,0,11,12,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274827 : Forces 13 101 13 [1,3,0,11,0,9,8,10,6,12,2,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step186316 : Forces 13 101 12 [1,3,0,11,0,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274825⟩, True.intro⟩, step274826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274828 : Forces 13 101 13 [1,3,0,0,11,9,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274829 : Forces 13 101 13 [1,3,12,0,11,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360924 : Forces 13 101 14 [1,3,0,12,11,9,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360925 : Forces 13 101 14 [1,3,13,12,11,9,8,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360926 : Forces 13 101 14 [1,3,0,12,11,9,8,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274830 : Forces 13 101 13 [1,3,0,12,11,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274831 : Forces 13 101 13 [1,3,0,0,11,9,8,10,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step186317 : Forces 13 101 12 [1,3,0,0,11,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274829⟩, step274830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186318 : Forces 13 101 12 [1,3,0,0,0,9,8,10,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116686 : Forces 13 101 11 [1,3,0,0,0,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186315⟩, step186316⟩, step186317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116687 : Forces 13 101 11 [1,3,0,0,0,9,8,0,6,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62961 : Forces 13 101 10 [1,3,0,0,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116683⟩, step116684⟩, step116685⟩, True.intro⟩, True.intro⟩, step116686⟩, True.intro⟩, step116687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116688 : Forces 13 101 11 [1,3,0,0,0,0,8,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116689 : Forces 13 101 11 [1,3,10,0,0,0,8,9,6,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5286962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step186319 : Forces 13 101 12 [1,3,0,10,0,0,8,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186320 : Forces 13 101 12 [1,3,11,10,0,0,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274832 : Forces 13 101 13 [1,3,0,10,11,0,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274833 : Forces 13 101 13 [1,3,12,10,11,0,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274834 : Forces 13 101 13 [1,3,0,10,11,12,8,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274835 : Forces 13 101 13 [1,3,0,10,11,0,8,9,6,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186321 : Forces 13 101 12 [1,3,0,10,11,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274833⟩, True.intro⟩, True.intro⟩, step274834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274836 : Forces 13 101 13 [1,3,0,10,0,11,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274837 : Forces 13 101 13 [1,3,12,10,0,11,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274838 : Forces 13 101 13 [1,3,0,10,12,11,8,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274839 : Forces 13 101 13 [1,3,0,10,0,11,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186322 : Forces 13 101 12 [1,3,0,10,0,11,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274837⟩, True.intro⟩, step274838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186323 : Forces 13 101 12 [1,3,0,10,0,0,8,9,6,11,2,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step116690 : Forces 13 101 11 [1,3,0,10,0,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186320⟩, True.intro⟩, step186321⟩, step186322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186324 : Forces 13 101 12 [1,3,0,0,10,0,8,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step186325 : Forces 13 101 12 [1,3,11,0,10,0,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274840 : Forces 13 101 13 [1,3,0,11,10,0,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274841 : Forces 13 101 13 [1,3,12,11,10,0,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360927 : Forces 13 101 14 [1,3,0,11,10,12,8,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360928 : Forces 13 101 14 [1,3,13,11,10,12,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360929 : Forces 13 101 14 [1,3,0,11,10,12,8,9,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274842 : Forces 13 101 13 [1,3,0,11,10,12,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274843 : Forces 13 101 13 [1,3,0,11,10,0,8,9,6,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186326 : Forces 13 101 12 [1,3,0,11,10,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274841⟩, True.intro⟩, True.intro⟩, step274842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274844 : Forces 13 101 13 [1,3,0,0,10,11,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274845 : Forces 13 101 13 [1,3,12,0,10,11,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360930 : Forces 13 101 14 [1,3,0,12,10,11,8,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360931 : Forces 13 101 14 [1,3,13,12,10,11,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360932 : Forces 13 101 14 [1,3,0,12,10,11,8,9,6,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274846 : Forces 13 101 13 [1,3,0,12,10,11,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274847 : Forces 13 101 13 [1,3,0,0,10,11,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186327 : Forces 13 101 12 [1,3,0,0,10,11,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274845⟩, step274846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186328 : Forces 13 101 12 [1,3,0,0,10,0,8,9,6,11,2,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step116691 : Forces 13 101 11 [1,3,0,0,10,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186325⟩, step186326⟩, True.intro⟩, step186327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186329 : Forces 13 101 12 [1,3,0,0,0,10,8,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step186330 : Forces 13 101 12 [1,3,11,0,0,10,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274848 : Forces 13 101 13 [1,3,0,11,0,10,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274849 : Forces 13 101 13 [1,3,12,11,0,10,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274850 : Forces 13 101 13 [1,3,0,11,12,10,8,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274851 : Forces 13 101 13 [1,3,0,11,0,10,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step186331 : Forces 13 101 12 [1,3,0,11,0,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274849⟩, True.intro⟩, step274850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274852 : Forces 13 101 13 [1,3,0,0,11,10,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274853 : Forces 13 101 13 [1,3,12,0,11,10,8,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274854 : Forces 13 101 13 [1,3,0,12,11,10,8,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274855 : Forces 13 101 13 [1,3,0,0,11,10,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step186332 : Forces 13 101 12 [1,3,0,0,11,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274853⟩, step274854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186333 : Forces 13 101 12 [1,3,0,0,0,10,8,9,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116692 : Forces 13 101 11 [1,3,0,0,0,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186330⟩, step186331⟩, step186332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116693 : Forces 13 101 11 [1,3,0,0,0,0,8,9,6,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62962 : Forces 13 101 10 [1,3,0,0,0,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step116688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116689⟩, step116690⟩, step116691⟩, step116692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62963 : Forces 13 101 10 [1,3,0,0,0,0,8,0,6,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29537 : Forces 13 101 9 [1,3,0,0,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step62957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62958⟩, step62959⟩, step62960⟩, step62961⟩, True.intro⟩, step62962⟩, True.intro⟩, step62963⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
