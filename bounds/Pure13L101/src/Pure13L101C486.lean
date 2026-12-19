import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6200 : Forces 13 101 7 [1,0,0,0,0,0,4,0,2,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step61451 : Forces 13 101 10 [1,6,0,0,0,0,4,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step114155 : Forces 13 101 11 [1,6,9,0,0,0,4,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step182140 : Forces 13 101 12 [1,6,9,10,0,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step269843 : Forces 13 101 13 [1,6,9,10,11,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269844 : Forces 13 101 13 [1,6,9,10,11,12,4,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step269845 : Forces 13 101 13 [1,6,9,10,11,0,4,12,2,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step269846 : Forces 13 101 13 [1,6,9,10,11,0,4,0,2,12,5,3] [] Required := by
  refine collision 2 4 8 11 19 ?_
  decide +kernel

theorem step182141 : Forces 13 101 12 [1,6,9,10,11,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269844⟩, True.intro⟩, step269845⟩, True.intro⟩, step269846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182142 : Forces 13 101 12 [1,6,9,10,0,11,4,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182143 : Forces 13 101 12 [1,6,9,10,0,0,4,11,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step182144 : Forces 13 101 12 [1,6,9,10,0,0,4,0,2,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step114156 : Forces 13 101 11 [1,6,9,10,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182141⟩, step182142⟩, True.intro⟩, step182143⟩, True.intro⟩, step182144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182145 : Forces 13 101 12 [1,6,9,0,10,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step269847 : Forces 13 101 13 [1,6,9,11,10,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269848 : Forces 13 101 13 [1,6,9,11,10,12,4,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step269849 : Forces 13 101 13 [1,6,9,11,10,0,4,12,2,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step269850 : Forces 13 101 13 [1,6,9,11,10,0,4,0,2,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step182146 : Forces 13 101 12 [1,6,9,11,10,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269848⟩, True.intro⟩, step269849⟩, True.intro⟩, step269850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182147 : Forces 13 101 12 [1,6,9,0,10,11,4,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182148 : Forces 13 101 12 [1,6,9,0,10,0,4,11,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step182149 : Forces 13 101 12 [1,6,9,0,10,0,4,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114157 : Forces 13 101 11 [1,6,9,0,10,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182146⟩, True.intro⟩, step182147⟩, True.intro⟩, step182148⟩, True.intro⟩, step182149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182150 : Forces 13 101 12 [1,6,9,0,0,10,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182151 : Forces 13 101 12 [1,6,9,11,0,10,4,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step269851 : Forces 13 101 13 [1,6,9,0,11,10,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269852 : Forces 13 101 13 [1,6,9,12,11,10,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step269853 : Forces 13 101 13 [1,6,9,0,11,10,4,12,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269854 : Forces 13 101 13 [1,6,9,0,11,10,4,0,2,12,5,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step182152 : Forces 13 101 12 [1,6,9,0,11,10,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269853⟩, True.intro⟩, step269854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182153 : Forces 13 101 12 [1,6,9,0,0,10,4,11,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step182154 : Forces 13 101 12 [1,6,9,0,0,10,4,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114158 : Forces 13 101 11 [1,6,9,0,0,10,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182151⟩, step182152⟩, True.intro⟩, True.intro⟩, step182153⟩, True.intro⟩, step182154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114159 : Forces 13 101 11 [1,6,9,0,0,0,4,10,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 16 ?_
  decide +kernel

theorem step114160 : Forces 13 101 11 [1,6,9,0,0,0,4,0,2,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step61452 : Forces 13 101 10 [1,6,9,0,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114156⟩, step114157⟩, step114158⟩, True.intro⟩, step114159⟩, True.intro⟩, step114160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114161 : Forces 13 101 11 [1,6,0,9,0,0,4,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step182155 : Forces 13 101 12 [1,6,10,9,0,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step269855 : Forces 13 101 13 [1,6,10,9,11,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269856 : Forces 13 101 13 [1,6,10,9,11,12,4,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step269857 : Forces 13 101 13 [1,6,10,9,11,0,4,12,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step269858 : Forces 13 101 13 [1,6,10,9,11,0,4,0,2,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step182156 : Forces 13 101 12 [1,6,10,9,11,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269856⟩, True.intro⟩, step269857⟩, True.intro⟩, step269858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182157 : Forces 13 101 12 [1,6,10,9,0,11,4,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step182158 : Forces 13 101 12 [1,6,10,9,0,0,4,11,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step182159 : Forces 13 101 12 [1,6,10,9,0,0,4,0,2,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step114162 : Forces 13 101 11 [1,6,10,9,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182156⟩, step182157⟩, True.intro⟩, step182158⟩, True.intro⟩, step182159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182160 : Forces 13 101 12 [1,6,0,9,10,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step269859 : Forces 13 101 13 [1,6,11,9,10,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269860 : Forces 13 101 13 [1,6,11,9,10,12,4,0,2,0,5,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269861 : Forces 13 101 13 [1,6,11,9,10,0,4,12,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step269862 : Forces 13 101 13 [1,6,11,9,10,0,4,0,2,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step182161 : Forces 13 101 12 [1,6,11,9,10,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269860⟩, True.intro⟩, step269861⟩, True.intro⟩, step269862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269863 : Forces 13 101 13 [1,6,0,9,10,11,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269864 : Forces 13 101 13 [1,6,12,9,10,11,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step269865 : Forces 13 101 13 [1,6,0,9,10,11,4,12,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269866 : Forces 13 101 13 [1,6,0,9,10,11,4,0,2,12,5,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step182162 : Forces 13 101 12 [1,6,0,9,10,11,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269865⟩, True.intro⟩, step269866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182163 : Forces 13 101 12 [1,6,0,9,10,0,4,11,2,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step182164 : Forces 13 101 12 [1,6,0,9,10,0,4,0,2,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step114163 : Forces 13 101 11 [1,6,0,9,10,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182161⟩, True.intro⟩, True.intro⟩, step182162⟩, True.intro⟩, step182163⟩, True.intro⟩, step182164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114164 : Forces 13 101 11 [1,6,0,9,0,10,4,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step114165 : Forces 13 101 11 [1,6,0,9,0,0,4,10,2,0,5,3] [] Required := by
  refine priced 10001 [(556,p 0x19314918a40a51c9a239482c518828c2),(555,p 0xc98a48b52099e31482c418820c2),(1111,p 0x34529418c6)] ?_
  decide +kernel

theorem step114166 : Forces 13 101 11 [1,6,0,9,0,0,4,0,2,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61453 : Forces 13 101 10 [1,6,0,9,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114162⟩, True.intro⟩, step114163⟩, step114164⟩, True.intro⟩, step114165⟩, True.intro⟩, step114166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114167 : Forces 13 101 11 [1,6,0,0,9,0,4,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182165 : Forces 13 101 12 [1,6,10,0,9,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step269867 : Forces 13 101 13 [1,6,10,11,9,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269868 : Forces 13 101 13 [1,6,10,11,9,12,4,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step269869 : Forces 13 101 13 [1,6,10,11,9,0,4,12,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step269870 : Forces 13 101 13 [1,6,10,11,9,0,4,0,2,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step182166 : Forces 13 101 12 [1,6,10,11,9,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269868⟩, True.intro⟩, step269869⟩, True.intro⟩, step269870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269871 : Forces 13 101 13 [1,6,10,0,9,11,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358708 : Forces 13 101 14 [1,6,10,12,9,11,4,0,2,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358709 : Forces 13 101 14 [1,6,10,12,9,11,4,13,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step358710 : Forces 13 101 14 [1,6,10,12,9,11,4,0,2,13,5,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step269872 : Forces 13 101 13 [1,6,10,12,9,11,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step358708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358709⟩, True.intro⟩, step358710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269873 : Forces 13 101 13 [1,6,10,0,9,11,4,12,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step269874 : Forces 13 101 13 [1,6,10,0,9,11,4,0,2,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step182167 : Forces 13 101 12 [1,6,10,0,9,11,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269873⟩, True.intro⟩, step269874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182168 : Forces 13 101 12 [1,6,10,0,9,0,4,11,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step182169 : Forces 13 101 12 [1,6,10,0,9,0,4,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114168 : Forces 13 101 11 [1,6,10,0,9,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182166⟩, True.intro⟩, step182167⟩, True.intro⟩, step182168⟩, True.intro⟩, step182169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182170 : Forces 13 101 12 [1,6,0,10,9,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step269875 : Forces 13 101 13 [1,6,11,10,9,0,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269876 : Forces 13 101 13 [1,6,11,10,9,12,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step269877 : Forces 13 101 13 [1,6,11,10,9,0,4,12,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step269878 : Forces 13 101 13 [1,6,11,10,9,0,4,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182171 : Forces 13 101 12 [1,6,11,10,9,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269876⟩, True.intro⟩, step269877⟩, True.intro⟩, step269878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269879 : Forces 13 101 13 [1,6,0,10,9,11,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269880 : Forces 13 101 13 [1,6,12,10,9,11,4,0,2,0,5,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step269881 : Forces 13 101 13 [1,6,0,10,9,11,4,12,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269882 : Forces 13 101 13 [1,6,0,10,9,11,4,0,2,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step182172 : Forces 13 101 12 [1,6,0,10,9,11,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269881⟩, True.intro⟩, step269882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182173 : Forces 13 101 12 [1,6,0,10,9,0,4,11,2,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step182174 : Forces 13 101 12 [1,6,0,10,9,0,4,0,2,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step114169 : Forces 13 101 11 [1,6,0,10,9,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182171⟩, True.intro⟩, True.intro⟩, step182172⟩, True.intro⟩, step182173⟩, True.intro⟩, step182174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182175 : Forces 13 101 12 [1,6,0,0,9,10,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269883 : Forces 13 101 13 [1,6,11,0,9,10,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269884 : Forces 13 101 13 [1,6,11,12,9,10,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269885 : Forces 13 101 13 [1,6,11,0,9,10,4,12,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269886 : Forces 13 101 13 [1,6,11,0,9,10,4,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182176 : Forces 13 101 12 [1,6,11,0,9,10,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269885⟩, True.intro⟩, step269886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269887 : Forces 13 101 13 [1,6,0,11,9,10,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269888 : Forces 13 101 13 [1,6,12,11,9,10,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269889 : Forces 13 101 13 [1,6,0,11,9,10,4,12,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269890 : Forces 13 101 13 [1,6,0,11,9,10,4,0,2,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step182177 : Forces 13 101 12 [1,6,0,11,9,10,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269889⟩, True.intro⟩, step269890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182178 : Forces 13 101 12 [1,6,0,0,9,10,4,11,2,0,5,3] [] Required := by
  refine priced 9997 [(588,p 0x326292314814a38d2c418820c2),(588,p 0x19314914a40d24418820c2),(2353,p 0x1218c6)] ?_
  decide +kernel

theorem step182179 : Forces 13 101 12 [1,6,0,0,9,10,4,0,2,11,5,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step114170 : Forces 13 101 11 [1,6,0,0,9,10,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182176⟩, step182177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182178⟩, True.intro⟩, step182179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114171 : Forces 13 101 11 [1,6,0,0,9,0,4,10,2,0,5,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step114172 : Forces 13 101 11 [1,6,0,0,9,0,4,0,2,10,5,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61454 : Forces 13 101 10 [1,6,0,0,9,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114168⟩, step114169⟩, True.intro⟩, step114170⟩, True.intro⟩, step114171⟩, True.intro⟩, step114172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114173 : Forces 13 101 11 [1,6,0,0,0,9,4,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182180 : Forces 13 101 12 [1,6,10,0,0,9,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182181 : Forces 13 101 12 [1,6,10,11,0,9,4,0,2,0,5,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step269891 : Forces 13 101 13 [1,6,10,0,11,9,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269892 : Forces 13 101 13 [1,6,10,12,11,9,4,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step269893 : Forces 13 101 13 [1,6,10,0,11,9,4,12,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step269894 : Forces 13 101 13 [1,6,10,0,11,9,4,0,2,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step182182 : Forces 13 101 12 [1,6,10,0,11,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269893⟩, True.intro⟩, step269894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182183 : Forces 13 101 12 [1,6,10,0,0,9,4,11,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182184 : Forces 13 101 12 [1,6,10,0,0,9,4,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114174 : Forces 13 101 11 [1,6,10,0,0,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182181⟩, step182182⟩, True.intro⟩, True.intro⟩, step182183⟩, True.intro⟩, step182184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114175 : Forces 13 101 11 [1,6,0,10,0,9,4,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step182185 : Forces 13 101 12 [1,6,0,0,10,9,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269895 : Forces 13 101 13 [1,6,11,0,10,9,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269896 : Forces 13 101 13 [1,6,11,12,10,9,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269897 : Forces 13 101 13 [1,6,11,0,10,9,4,12,2,0,5,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step269898 : Forces 13 101 13 [1,6,11,0,10,9,4,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182186 : Forces 13 101 12 [1,6,11,0,10,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269897⟩, True.intro⟩, step269898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269899 : Forces 13 101 13 [1,6,0,11,10,9,4,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269900 : Forces 13 101 13 [1,6,12,11,10,9,4,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269901 : Forces 13 101 13 [1,6,0,11,10,9,4,12,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269902 : Forces 13 101 13 [1,6,0,11,10,9,4,0,2,12,5,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step182187 : Forces 13 101 12 [1,6,0,11,10,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269901⟩, True.intro⟩, step269902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182188 : Forces 13 101 12 [1,6,0,0,10,9,4,11,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182189 : Forces 13 101 12 [1,6,0,0,10,9,4,0,2,11,5,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step114176 : Forces 13 101 11 [1,6,0,0,10,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182186⟩, step182187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182188⟩, True.intro⟩, step182189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114177 : Forces 13 101 11 [1,6,0,0,0,9,4,10,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step114178 : Forces 13 101 11 [1,6,0,0,0,9,4,0,2,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61455 : Forces 13 101 10 [1,6,0,0,0,9,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114174⟩, step114175⟩, step114176⟩, True.intro⟩, True.intro⟩, step114177⟩, True.intro⟩, step114178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61456 : Forces 13 101 10 [1,6,0,0,0,0,4,9,2,0,5,3] [] Required := by
  refine priced 10001 [(455,p 0x326292314818a3934cd2c518828c2),(454,p 0x326292314814a3933cd2c418820c2),(2727,p 0x1a59218c6)] ?_
  decide +kernel

theorem step61457 : Forces 13 101 10 [1,6,0,0,0,0,4,0,2,9,5,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28851 : Forces 13 101 9 [1,6,0,0,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61452⟩, step61453⟩, step61454⟩, step61455⟩, True.intro⟩, step61456⟩, True.intro⟩, step61457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13255 : Forces 13 101 8 [1,6,0,0,0,0,4,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28851
  decide +kernel

theorem step6201 : Forces 13 101 7 [1,6,0,0,0,0,4,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step13255
  decide +kernel

theorem step13256 : Forces 13 101 8 [1,0,6,0,0,0,4,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13257 : Forces 13 101 8 [1,7,6,0,0,0,4,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13258 : Forces 13 101 8 [1,0,6,7,0,0,4,0,2,0,5,3] [] Required := by
  refine priced 10000 [(169,p 0x32629264c41c9a639481ca31e3882),(170,p 0x32629264b41c9a239481ca3162882),(1017,p 0x3262924c941c89e294814a3122082),(127,p 0x264a0e18c60e1882)] ?_
  decide +kernel

theorem step61458 : Forces 13 101 10 [1,0,6,0,7,0,4,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182190 : Forces 13 101 12 [1,9,6,0,7,0,4,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182191 : Forces 13 101 12 [1,9,6,11,7,0,4,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step182192 : Forces 13 101 12 [1,9,6,0,7,11,4,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182193 : Forces 13 101 12 [1,9,6,0,7,0,4,11,2,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step182194 : Forces 13 101 12 [1,9,6,0,7,0,4,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114179 : Forces 13 101 11 [1,9,6,0,7,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182191⟩, True.intro⟩, step182192⟩, True.intro⟩, step182193⟩, True.intro⟩, step182194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61459 : Forces 13 101 10 [1,9,6,0,7,0,4,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step114179
  decide +kernel

theorem step61460 : Forces 13 101 10 [1,0,6,9,7,0,4,0,2,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61461 : Forces 13 101 10 [1,0,6,0,7,9,4,0,2,0,5,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61462 : Forces 13 101 10 [1,0,6,0,7,0,4,9,2,0,5,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61463 : Forces 13 101 10 [1,0,6,0,7,0,4,0,2,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28852 : Forces 13 101 9 [1,0,6,0,7,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61459⟩, True.intro⟩, step61460⟩, True.intro⟩, step61461⟩, True.intro⟩, step61462⟩, True.intro⟩, step61463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13259 : Forces 13 101 8 [1,0,6,0,7,0,4,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28852
  decide +kernel

theorem step13260 : Forces 13 101 8 [1,0,6,0,0,7,4,0,2,0,5,3] [] Required := by
  refine priced 10000 [(174,p 0x32629264b41c520c4cf1c831a3082),(896,p 0x3262924c941c4a0c3cd1483122082),(398,p 0x3262924c941c420c3cb10830e1882),(49,p 0x172949264a0e3c910830e1882),(274,p 0x14a50e1882)] ?_
  decide +kernel

theorem step13261 : Forces 13 101 8 [1,0,6,0,0,0,4,7,2,0,5,3] [] Required := by
  refine priced 5000 [(254,p 0x326292314818a3954cf1c83162882),(117,p 0x326292314818a39344b1483162882),(293,p 0x14a5112c910830e1882),(215,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step13262 : Forces 13 101 8 [1,0,6,0,0,0,4,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step6202 : Forces 13 101 7 [1,0,6,0,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13257⟩, True.intro⟩, step13258⟩, step13259⟩, step13260⟩, True.intro⟩, step13261⟩, True.intro⟩, step13262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6203 : Forces 13 101 7 [1,0,0,6,0,0,4,0,2,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x64c524a9483933c72905962882),(1,p 0x64c524a9483933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step13263 : Forces 13 101 8 [1,0,0,0,6,0,4,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step13264 : Forces 13 101 8 [1,7,0,0,6,0,4,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13265 : Forces 13 101 8 [1,0,7,0,6,0,4,0,2,0,5,3] [] Required := by
  refine priced 10001 [(313,p 0x32629264b41c992628f1c83162882),(312,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step13266 : Forces 13 101 8 [1,0,0,7,6,0,4,0,2,0,5,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step13267 : Forces 13 101 8 [1,0,0,0,6,7,4,0,2,0,5,3] [] Required := by
  refine priced 4998 [(128,p 0x32629264c41c5a0c29052679e3882),(513,p 0x193149264a0e21061a58e1882),(513,p 0x38a1082)] ?_
  decide +kernel

theorem step13268 : Forces 13 101 8 [1,0,0,0,6,0,4,7,2,0,5,3] [] Required := by
  refine priced 9996 [(172,p 0x326292314818a39524c51e5962882),(690,p 0x19314918a41320c51e5962882),(172,p 0x19314918a41320c51e5922082),(115,p 0x3c631438a1082)] ?_
  decide +kernel

theorem step13269 : Forces 13 101 8 [1,0,0,0,6,0,4,0,2,7,5,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step6204 : Forces 13 101 7 [1,0,0,0,6,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13264⟩, step13265⟩, step13266⟩, True.intro⟩, step13267⟩, True.intro⟩, step13268⟩, True.intro⟩, step13269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6205 : Forces 13 101 7 [1,0,0,0,0,6,4,0,2,0,5,3] [] Required := by
  refine priced 10002 [(1000,p 0x64c524992838941879e5922082),(667,p 0x64c524992838941879648e1882),(333,p 0x529438a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6206 : Forces 13 101 7 [1,0,0,0,0,0,4,6,2,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step6207 : Forces 13 101 7 [1,0,0,0,0,0,4,0,2,6,5,3] [] Required := by
  refine collision 8 10 10 12 8 ?_
  decide +kernel

theorem step2392 : Forces 13 101 6 [1,0,0,0,0,0,4,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step6200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6201⟩, step6202⟩, step6203⟩, step6204⟩, step6205⟩, True.intro⟩, step6206⟩, True.intro⟩, step6207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step783 : Forces 13 101 5 [1,0,0,0,0,0,0,4,2,0,0,3] [] Required := by
  refine priced 10001 [(828,p 0x32c98a48c520aa699a6962882),(64,p 0x32c98a48c5209a699a5922082),(127,p 0x32c98a48c5209a66964922082),(127,p 0x18b59118c61248e1882),(383,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step784 : Forces 13 101 5 [1,0,0,0,0,0,0,0,2,4,0,3] [] Required := by
  refine priced 10000 [(312,p 0x3262d4316932caa99e79a3082),(147,p 0x3262d431692ea9e79a4922082),(607,p 0x3262d431692a99e79a4922082),(148,p 0x3262d431692a99e79a48e1882),(147,p 0x3262d431692a79e79648e1882),(74,p 0x3262d42d692279e69238e1882),(6,p 0x2d6b0e738529438e1882),(62,p 0xb5ac39ce14a50a1082),(6,p 0x39ce14a50a1082),(360,p 0xa1082)] ?_
  decide +kernel

theorem step2393 : Forces 13 101 6 [1,0,0,0,0,0,0,0,2,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x193149329a689e5962882),(1,p 0x193149269a279a4922082),(1,p 0x314a2689e69638e1882)] ?_
  decide +kernel

theorem step28853 : Forces 13 101 9 [1,5,0,0,0,0,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
