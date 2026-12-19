import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step132286 : Forces 13 101 11 [1,3,0,0,0,9,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step208748 : Forces 13 101 12 [1,3,10,0,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step301200 : Forces 13 101 13 [1,3,10,11,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step301201 : Forces 13 101 13 [1,3,10,11,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step437943 : Forces 13 101 16 [1,3,10,11,0,9,8,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437944 : Forces 13 101 16 [1,3,10,11,15,9,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step437945 : Forces 13 101 16 [1,3,10,11,0,9,8,12,6,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step417284 : Forces 13 101 15 [1,3,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375869 : Forces 13 101 14 [1,3,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417284
  decide +kernel

theorem step301202 : Forces 13 101 13 [1,3,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375869
  decide +kernel

theorem step301203 : Forces 13 101 13 [1,3,10,11,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208749 : Forces 13 101 12 [1,3,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301201⟩, True.intro⟩, True.intro⟩, step301202⟩, True.intro⟩, step301203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301204 : Forces 13 101 13 [1,3,10,0,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437946 : Forces 13 101 16 [1,3,10,12,11,9,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437947 : Forces 13 101 16 [1,3,10,12,11,9,8,15,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step437948 : Forces 13 101 16 [1,3,10,12,11,9,8,0,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step417285 : Forces 13 101 15 [1,3,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437947⟩, True.intro⟩, step437948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375870 : Forces 13 101 14 [1,3,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417285
  decide +kernel

theorem step301205 : Forces 13 101 13 [1,3,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375870
  decide +kernel

theorem step301206 : Forces 13 101 13 [1,3,10,0,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301207 : Forces 13 101 13 [1,3,10,0,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208750 : Forces 13 101 12 [1,3,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301206⟩, True.intro⟩, step301207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208751 : Forces 13 101 12 [1,3,10,0,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208752 : Forces 13 101 12 [1,3,10,0,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step132287 : Forces 13 101 11 [1,3,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208749⟩, step208750⟩, True.intro⟩, True.intro⟩, step208751⟩, True.intro⟩, step208752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208753 : Forces 13 101 12 [1,3,0,10,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step301208 : Forces 13 101 13 [1,3,11,10,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step301209 : Forces 13 101 13 [1,3,11,10,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375871 : Forces 13 101 14 [1,3,11,10,0,9,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step446321 : Forces 13 101 17 [1,3,11,10,13,9,8,12,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step446322 : Forces 13 101 17 [1,3,11,10,13,9,8,12,6,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437949 : Forces 13 101 16 [1,3,11,10,13,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step446321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417286 : Forces 13 101 15 [1,3,11,10,13,9,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step437949
  decide +kernel

theorem step375872 : Forces 13 101 14 [1,3,11,10,13,9,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step417286
  decide +kernel

theorem step375873 : Forces 13 101 14 [1,3,11,10,0,9,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301210 : Forces 13 101 13 [1,3,11,10,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301211 : Forces 13 101 13 [1,3,11,10,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208754 : Forces 13 101 12 [1,3,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301209⟩, True.intro⟩, True.intro⟩, step301210⟩, True.intro⟩, step301211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301212 : Forces 13 101 13 [1,3,0,10,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375874 : Forces 13 101 14 [1,3,12,10,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375875 : Forces 13 101 14 [1,3,12,10,11,9,8,13,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step375876 : Forces 13 101 14 [1,3,12,10,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301213 : Forces 13 101 13 [1,3,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375875⟩, True.intro⟩, step375876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301214 : Forces 13 101 13 [1,3,0,10,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301215 : Forces 13 101 13 [1,3,0,10,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208755 : Forces 13 101 12 [1,3,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301214⟩, True.intro⟩, step301215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208756 : Forces 13 101 12 [1,3,0,10,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208757 : Forces 13 101 12 [1,3,0,10,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step132288 : Forces 13 101 11 [1,3,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208754⟩, True.intro⟩, step208755⟩, True.intro⟩, True.intro⟩, step208756⟩, True.intro⟩, step208757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208758 : Forces 13 101 12 [1,3,0,0,10,9,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step301216 : Forces 13 101 13 [1,3,11,0,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301217 : Forces 13 101 13 [1,3,11,12,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step375877 : Forces 13 101 14 [1,3,11,0,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375878 : Forces 13 101 14 [1,3,11,13,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step375879 : Forces 13 101 14 [1,3,11,0,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301218 : Forces 13 101 13 [1,3,11,0,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301219 : Forces 13 101 13 [1,3,11,0,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208759 : Forces 13 101 12 [1,3,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301218⟩, True.intro⟩, step301219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301220 : Forces 13 101 13 [1,3,0,11,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301221 : Forces 13 101 13 [1,3,12,11,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step375880 : Forces 13 101 14 [1,3,0,11,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375881 : Forces 13 101 14 [1,3,13,11,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step375882 : Forces 13 101 14 [1,3,0,11,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301222 : Forces 13 101 13 [1,3,0,11,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301223 : Forces 13 101 13 [1,3,0,11,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208760 : Forces 13 101 12 [1,3,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301222⟩, True.intro⟩, step301223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208761 : Forces 13 101 12 [1,3,0,0,10,9,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208762 : Forces 13 101 12 [1,3,0,0,10,9,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step132289 : Forces 13 101 11 [1,3,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208759⟩, step208760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208761⟩, True.intro⟩, step208762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208763 : Forces 13 101 12 [1,3,0,0,0,9,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step301224 : Forces 13 101 13 [1,3,11,0,0,9,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step301225 : Forces 13 101 13 [1,3,11,12,0,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step375883 : Forces 13 101 14 [1,3,11,0,12,9,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375884 : Forces 13 101 14 [1,3,11,13,12,9,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375885 : Forces 13 101 14 [1,3,11,0,12,9,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step301226 : Forces 13 101 13 [1,3,11,0,12,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301227 : Forces 13 101 13 [1,3,11,0,0,9,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208764 : Forces 13 101 12 [1,3,11,0,0,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301225⟩, step301226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301228 : Forces 13 101 13 [1,3,0,11,0,9,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301229 : Forces 13 101 13 [1,3,12,11,0,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375886 : Forces 13 101 14 [1,3,0,11,12,9,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375887 : Forces 13 101 14 [1,3,13,11,12,9,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375888 : Forces 13 101 14 [1,3,0,11,12,9,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step301230 : Forces 13 101 13 [1,3,0,11,12,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301231 : Forces 13 101 13 [1,3,0,11,0,9,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208765 : Forces 13 101 12 [1,3,0,11,0,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301229⟩, True.intro⟩, step301230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301232 : Forces 13 101 13 [1,3,0,0,11,9,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301233 : Forces 13 101 13 [1,3,12,0,11,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375889 : Forces 13 101 14 [1,3,0,12,11,9,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375890 : Forces 13 101 14 [1,3,13,12,11,9,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375891 : Forces 13 101 14 [1,3,0,12,11,9,8,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301234 : Forces 13 101 13 [1,3,0,12,11,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301235 : Forces 13 101 13 [1,3,0,0,11,9,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208766 : Forces 13 101 12 [1,3,0,0,11,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301233⟩, step301234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208767 : Forces 13 101 12 [1,3,0,0,0,9,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132290 : Forces 13 101 11 [1,3,0,0,0,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208764⟩, step208765⟩, step208766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132291 : Forces 13 101 11 [1,3,0,0,0,9,8,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72695 : Forces 13 101 10 [1,3,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132287⟩, step132288⟩, step132289⟩, True.intro⟩, True.intro⟩, step132290⟩, True.intro⟩, step132291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132292 : Forces 13 101 11 [1,3,0,0,0,0,8,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step132293 : Forces 13 101 11 [1,3,10,0,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step208768 : Forces 13 101 12 [1,3,0,10,0,0,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208769 : Forces 13 101 12 [1,3,11,10,0,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301236 : Forces 13 101 13 [1,3,0,10,11,0,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301237 : Forces 13 101 13 [1,3,12,10,11,0,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301238 : Forces 13 101 13 [1,3,0,10,11,12,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step301239 : Forces 13 101 13 [1,3,0,10,11,0,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208770 : Forces 13 101 12 [1,3,0,10,11,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301237⟩, True.intro⟩, True.intro⟩, step301238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301240 : Forces 13 101 13 [1,3,0,10,0,11,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301241 : Forces 13 101 13 [1,3,12,10,0,11,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301242 : Forces 13 101 13 [1,3,0,10,12,11,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step301243 : Forces 13 101 13 [1,3,0,10,0,11,8,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208771 : Forces 13 101 12 [1,3,0,10,0,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301241⟩, True.intro⟩, step301242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208772 : Forces 13 101 12 [1,3,0,10,0,0,8,9,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132294 : Forces 13 101 11 [1,3,0,10,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208769⟩, True.intro⟩, step208770⟩, step208771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208773 : Forces 13 101 12 [1,3,0,0,10,0,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208774 : Forces 13 101 12 [1,3,11,0,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301244 : Forces 13 101 13 [1,3,0,11,10,0,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301245 : Forces 13 101 13 [1,3,12,11,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375892 : Forces 13 101 14 [1,3,0,11,10,12,8,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375893 : Forces 13 101 14 [1,3,13,11,10,12,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375894 : Forces 13 101 14 [1,3,0,11,10,12,8,9,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301246 : Forces 13 101 13 [1,3,0,11,10,12,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301247 : Forces 13 101 13 [1,3,0,11,10,0,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208775 : Forces 13 101 12 [1,3,0,11,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301245⟩, True.intro⟩, True.intro⟩, step301246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301248 : Forces 13 101 13 [1,3,0,0,10,11,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301249 : Forces 13 101 13 [1,3,12,0,10,11,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375895 : Forces 13 101 14 [1,3,0,12,10,11,8,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375896 : Forces 13 101 14 [1,3,13,12,10,11,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375897 : Forces 13 101 14 [1,3,0,12,10,11,8,9,6,13,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step301250 : Forces 13 101 13 [1,3,0,12,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301251 : Forces 13 101 13 [1,3,0,0,10,11,8,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208776 : Forces 13 101 12 [1,3,0,0,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301249⟩, step301250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208777 : Forces 13 101 12 [1,3,0,0,10,0,8,9,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132295 : Forces 13 101 11 [1,3,0,0,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208774⟩, step208775⟩, True.intro⟩, step208776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208778 : Forces 13 101 12 [1,3,0,0,0,10,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208779 : Forces 13 101 12 [1,3,11,0,0,10,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301252 : Forces 13 101 13 [1,3,0,11,0,10,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301253 : Forces 13 101 13 [1,3,12,11,0,10,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301254 : Forces 13 101 13 [1,3,0,11,12,10,8,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step301255 : Forces 13 101 13 [1,3,0,11,0,10,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208780 : Forces 13 101 12 [1,3,0,11,0,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301253⟩, True.intro⟩, step301254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301256 : Forces 13 101 13 [1,3,0,0,11,10,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301257 : Forces 13 101 13 [1,3,12,0,11,10,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301258 : Forces 13 101 13 [1,3,0,12,11,10,8,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step301259 : Forces 13 101 13 [1,3,0,0,11,10,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208781 : Forces 13 101 12 [1,3,0,0,11,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301257⟩, step301258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208782 : Forces 13 101 12 [1,3,0,0,0,10,8,9,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132296 : Forces 13 101 11 [1,3,0,0,0,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208779⟩, step208780⟩, step208781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132297 : Forces 13 101 11 [1,3,0,0,0,0,8,9,6,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72696 : Forces 13 101 10 [1,3,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step132292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132293⟩, step132294⟩, step132295⟩, step132296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72697 : Forces 13 101 10 [1,3,0,0,0,0,8,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
