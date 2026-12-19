import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31012 : Forces 13 101 9 [1,0,0,0,0,4,6,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step192100 : Forces 13 101 12 [1,8,0,0,0,4,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step280241 : Forces 13 101 13 [1,8,11,0,0,4,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363952 : Forces 13 101 14 [1,8,11,12,0,4,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363953 : Forces 13 101 14 [1,8,11,12,13,4,6,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363954 : Forces 13 101 14 [1,8,11,12,0,4,6,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363955 : Forces 13 101 14 [1,8,11,12,0,4,6,0,7,13,2,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step280242 : Forces 13 101 13 [1,8,11,12,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363953⟩, True.intro⟩, True.intro⟩, step363954⟩, True.intro⟩, step363955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363956 : Forces 13 101 14 [1,8,11,0,12,4,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411583 : Forces 13 101 15 [1,8,11,13,12,4,6,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411584 : Forces 13 101 15 [1,8,11,13,12,4,6,14,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step411585 : Forces 13 101 15 [1,8,11,13,12,4,6,0,7,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step363957 : Forces 13 101 14 [1,8,11,13,12,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step411583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411584⟩, True.intro⟩, step411585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363958 : Forces 13 101 14 [1,8,11,0,12,4,6,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363959 : Forces 13 101 14 [1,8,11,0,12,4,6,0,7,13,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step280243 : Forces 13 101 13 [1,8,11,0,12,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363958⟩, True.intro⟩, step363959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280244 : Forces 13 101 13 [1,8,11,0,0,4,6,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step280245 : Forces 13 101 13 [1,8,11,0,0,4,6,0,7,12,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step192101 : Forces 13 101 12 [1,8,11,0,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280242⟩, step280243⟩, True.intro⟩, True.intro⟩, step280244⟩, True.intro⟩, step280245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280246 : Forces 13 101 13 [1,8,0,11,0,4,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363960 : Forces 13 101 14 [1,8,12,11,0,4,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363961 : Forces 13 101 14 [1,8,12,11,13,4,6,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363962 : Forces 13 101 14 [1,8,12,11,0,4,6,13,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363963 : Forces 13 101 14 [1,8,12,11,0,4,6,0,7,13,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step280247 : Forces 13 101 13 [1,8,12,11,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363961⟩, True.intro⟩, True.intro⟩, step363962⟩, True.intro⟩, step363963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363964 : Forces 13 101 14 [1,8,0,11,12,4,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363965 : Forces 13 101 14 [1,8,13,11,12,4,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step363966 : Forces 13 101 14 [1,8,0,11,12,4,6,13,7,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363967 : Forces 13 101 14 [1,8,0,11,12,4,6,0,7,13,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step280248 : Forces 13 101 13 [1,8,0,11,12,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363966⟩, True.intro⟩, step363967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363968 : Forces 13 101 14 [1,8,0,11,0,4,6,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363969 : Forces 13 101 14 [1,8,13,11,0,4,6,12,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step363970 : Forces 13 101 14 [1,8,0,11,13,4,6,12,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step363971 : Forces 13 101 14 [1,8,0,11,0,4,6,12,7,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280249 : Forces 13 101 13 [1,8,0,11,0,4,6,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step363968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363969⟩, True.intro⟩, step363970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280250 : Forces 13 101 13 [1,8,0,11,0,4,6,0,7,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step192102 : Forces 13 101 12 [1,8,0,11,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280247⟩, True.intro⟩, step280248⟩, True.intro⟩, True.intro⟩, step280249⟩, True.intro⟩, step280250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280251 : Forces 13 101 13 [1,8,0,0,11,4,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280252 : Forces 13 101 13 [1,8,12,0,11,4,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step363972 : Forces 13 101 14 [1,8,0,12,11,4,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363973 : Forces 13 101 14 [1,8,13,12,11,4,6,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step363974 : Forces 13 101 14 [1,8,0,12,11,4,6,13,7,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363975 : Forces 13 101 14 [1,8,0,12,11,4,6,0,7,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280253 : Forces 13 101 13 [1,8,0,12,11,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step363972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363974⟩, True.intro⟩, step363975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280254 : Forces 13 101 13 [1,8,0,0,11,4,6,12,7,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xc98a48d24318818c2),(3333,p 0x1218c6)] ?_
  decide +kernel

theorem step280255 : Forces 13 101 13 [1,8,0,0,11,4,6,0,7,12,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step192103 : Forces 13 101 12 [1,8,0,0,11,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step280251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280252⟩, step280253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280254⟩, True.intro⟩, step280255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280256 : Forces 13 101 13 [1,8,0,0,0,4,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280257 : Forces 13 101 13 [1,8,12,0,0,4,6,11,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step363976 : Forces 13 101 14 [1,8,0,12,0,4,6,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363977 : Forces 13 101 14 [1,8,13,12,0,4,6,11,7,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step363978 : Forces 13 101 14 [1,8,0,12,13,4,6,11,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step363979 : Forces 13 101 14 [1,8,0,12,0,4,6,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280258 : Forces 13 101 13 [1,8,0,12,0,4,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step363976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363977⟩, True.intro⟩, step363978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280259 : Forces 13 101 13 [1,8,0,0,12,4,6,11,7,0,2,3] [] Required := by
  refine priced 15 [(1,p 0x64c5246290314718a3113c618830c2)] ?_
  decide +kernel

theorem step280260 : Forces 13 101 13 [1,8,0,0,0,4,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192104 : Forces 13 101 12 [1,8,0,0,0,4,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step280256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280257⟩, step280258⟩, step280259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192105 : Forces 13 101 12 [1,8,0,0,0,4,6,0,7,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step120609 : Forces 13 101 11 [1,8,0,0,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step192100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192101⟩, step192102⟩, step192103⟩, True.intro⟩, True.intro⟩, step192104⟩, True.intro⟩, step192105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65666 : Forces 13 101 10 [1,8,0,0,0,4,6,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120609
  decide +kernel

theorem step31013 : Forces 13 101 9 [1,8,0,0,0,4,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65666
  decide +kernel

theorem step65667 : Forces 13 101 10 [1,0,8,0,0,4,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step65668 : Forces 13 101 10 [1,9,8,0,0,4,6,0,7,0,2,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step65669 : Forces 13 101 10 [1,0,8,9,0,4,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65670 : Forces 13 101 10 [1,0,8,0,9,4,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(625,p 0x193149264a0e250610828f1883122082),(208,p 0x193149264a0e250610828d14830e1882),(834,p 0xc98a493250710830d10830e1882),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step65671 : Forces 13 101 10 [1,0,8,0,0,4,6,9,7,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step65672 : Forces 13 101 10 [1,0,8,0,0,4,6,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step31014 : Forces 13 101 9 [1,0,8,0,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65668⟩, True.intro⟩, step65669⟩, step65670⟩, True.intro⟩, True.intro⟩, step65671⟩, True.intro⟩, step65672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31015 : Forces 13 101 9 [1,0,0,8,0,4,6,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31016 : Forces 13 101 9 [1,0,0,0,8,4,6,0,7,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x32629254941c4a0c21051e6922082),(769,p 0x193149264a0e21061a48e1882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step31017 : Forces 13 101 9 [1,0,0,0,0,4,6,8,7,0,2,3] [] Required := by
  refine priced 9998 [(38,p 0x326292314818a38c518ca699e3882),(385,p 0x64c52489a4922082),(846,p 0x64c52479a4922082),(385,p 0x64b52479a48e1882),(308,p 0x69238a1082)] ?_
  decide +kernel

theorem step31018 : Forces 13 101 9 [1,0,0,0,0,4,6,0,7,8,2,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step14134 : Forces 13 101 8 [1,0,0,0,0,4,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step31012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31013⟩, step31014⟩, step31015⟩, step31016⟩, True.intro⟩, True.intro⟩, step31017⟩, True.intro⟩, step31018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14135 : Forces 13 101 8 [1,0,0,0,0,4,6,0,0,7,2,3] [] Required := by
  refine priced 10001 [(147,p 0x32c94838941889e6922082),(1618,p 0x32990838841879a48e1882),(294,p 0x26890838841869248a1082),(1029,p 0x21081238a1082)] ?_
  decide +kernel

theorem step14136 : Forces 13 101 8 [1,0,0,0,0,4,0,6,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step65673 : Forces 13 101 10 [1,7,0,0,0,4,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120610 : Forces 13 101 11 [1,7,9,0,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step192106 : Forces 13 101 12 [1,7,9,10,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step280261 : Forces 13 101 13 [1,7,9,10,11,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280262 : Forces 13 101 13 [1,7,9,10,11,4,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280263 : Forces 13 101 13 [1,7,9,10,11,4,0,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280264 : Forces 13 101 13 [1,7,9,10,11,4,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192107 : Forces 13 101 12 [1,7,9,10,11,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280262⟩, True.intro⟩, step280263⟩, step280264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192108 : Forces 13 101 12 [1,7,9,10,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step192109 : Forces 13 101 12 [1,7,9,10,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192110 : Forces 13 101 12 [1,7,9,10,0,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120611 : Forces 13 101 11 [1,7,9,10,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192107⟩, True.intro⟩, step192108⟩, True.intro⟩, step192109⟩, step192110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192111 : Forces 13 101 12 [1,7,9,0,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280265 : Forces 13 101 13 [1,7,9,11,10,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280266 : Forces 13 101 13 [1,7,9,11,10,4,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280267 : Forces 13 101 13 [1,7,9,11,10,4,0,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280268 : Forces 13 101 13 [1,7,9,11,10,4,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192112 : Forces 13 101 12 [1,7,9,11,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280266⟩, True.intro⟩, step280267⟩, step280268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192113 : Forces 13 101 12 [1,7,9,0,10,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step192114 : Forces 13 101 12 [1,7,9,0,10,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192115 : Forces 13 101 12 [1,7,9,0,10,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120612 : Forces 13 101 11 [1,7,9,0,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192112⟩, True.intro⟩, True.intro⟩, step192113⟩, True.intro⟩, step192114⟩, step192115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120613 : Forces 13 101 11 [1,7,9,0,0,4,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step120614 : Forces 13 101 11 [1,7,9,0,0,4,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step192116 : Forces 13 101 12 [1,7,9,0,0,4,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step363980 : Forces 13 101 14 [1,7,9,11,0,4,0,6,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step363981 : Forces 13 101 14 [1,7,9,11,13,4,0,6,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step363982 : Forces 13 101 14 [1,7,9,11,0,4,13,6,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step363983 : Forces 13 101 14 [1,7,9,11,0,4,0,6,13,10,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step280269 : Forces 13 101 13 [1,7,9,11,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step363980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363981⟩, True.intro⟩, step363982⟩, True.intro⟩, step363983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192117 : Forces 13 101 12 [1,7,9,11,0,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280269
  decide +kernel

theorem step192118 : Forces 13 101 12 [1,7,9,0,11,4,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step192119 : Forces 13 101 12 [1,7,9,0,0,4,11,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192120 : Forces 13 101 12 [1,7,9,0,0,4,0,6,11,10,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step120615 : Forces 13 101 11 [1,7,9,0,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step192116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192117⟩, step192118⟩, True.intro⟩, step192119⟩, True.intro⟩, step192120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65674 : Forces 13 101 10 [1,7,9,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120611⟩, step120612⟩, True.intro⟩, step120613⟩, True.intro⟩, step120614⟩, step120615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120616 : Forces 13 101 11 [1,7,0,9,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step192121 : Forces 13 101 12 [1,7,10,9,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step280270 : Forces 13 101 13 [1,7,10,9,11,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280271 : Forces 13 101 13 [1,7,10,9,11,4,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280272 : Forces 13 101 13 [1,7,10,9,11,4,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280273 : Forces 13 101 13 [1,7,10,9,11,4,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192122 : Forces 13 101 12 [1,7,10,9,11,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280271⟩, True.intro⟩, step280272⟩, step280273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192123 : Forces 13 101 12 [1,7,10,9,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step192124 : Forces 13 101 12 [1,7,10,9,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step280274 : Forces 13 101 13 [1,7,10,9,0,4,0,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step280275 : Forces 13 101 13 [1,7,10,9,12,4,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step280276 : Forces 13 101 13 [1,7,10,9,0,4,12,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step280277 : Forces 13 101 13 [1,7,10,9,0,4,0,6,12,11,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step192125 : Forces 13 101 12 [1,7,10,9,0,4,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step280274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280275⟩, True.intro⟩, step280276⟩, True.intro⟩, step280277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120617 : Forces 13 101 11 [1,7,10,9,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192122⟩, True.intro⟩, step192123⟩, True.intro⟩, step192124⟩, step192125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192126 : Forces 13 101 12 [1,7,0,9,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step192127 : Forces 13 101 12 [1,7,11,9,10,4,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280278 : Forces 13 101 13 [1,7,0,9,10,4,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280279 : Forces 13 101 13 [1,7,12,9,10,4,11,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step363984 : Forces 13 101 14 [1,7,0,9,10,4,11,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363985 : Forces 13 101 14 [1,7,13,9,10,4,11,6,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363986 : Forces 13 101 14 [1,7,0,9,10,4,11,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280280 : Forces 13 101 13 [1,7,0,9,10,4,11,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step363984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280281 : Forces 13 101 13 [1,7,0,9,10,4,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192128 : Forces 13 101 12 [1,7,0,9,10,4,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280280⟩, step280281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280282 : Forces 13 101 13 [1,7,0,9,10,4,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280283 : Forces 13 101 13 [1,7,12,9,10,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step363987 : Forces 13 101 14 [1,7,0,9,10,4,12,6,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363988 : Forces 13 101 14 [1,7,13,9,10,4,12,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363989 : Forces 13 101 14 [1,7,0,9,10,4,12,6,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280284 : Forces 13 101 13 [1,7,0,9,10,4,12,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step363987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280285 : Forces 13 101 13 [1,7,0,9,10,4,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192129 : Forces 13 101 12 [1,7,0,9,10,4,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280284⟩, True.intro⟩, True.intro⟩, step280285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280286 : Forces 13 101 13 [1,7,0,9,10,4,0,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step280287 : Forces 13 101 13 [1,7,12,9,10,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280288 : Forces 13 101 13 [1,7,0,9,10,4,12,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step280289 : Forces 13 101 13 [1,7,0,9,10,4,0,6,12,11,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step192130 : Forces 13 101 12 [1,7,0,9,10,4,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step280286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280288⟩, True.intro⟩, step280289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120618 : Forces 13 101 11 [1,7,0,9,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192128⟩, True.intro⟩, step192129⟩, step192130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192131 : Forces 13 101 12 [1,7,0,9,0,4,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192132 : Forces 13 101 12 [1,7,11,9,0,4,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step192133 : Forces 13 101 12 [1,7,0,9,11,4,10,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step280290 : Forces 13 101 13 [1,7,0,9,0,4,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280291 : Forces 13 101 13 [1,7,12,9,0,4,10,6,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step280292 : Forces 13 101 13 [1,7,0,9,12,4,10,6,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step280293 : Forces 13 101 13 [1,7,0,9,0,4,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192134 : Forces 13 101 12 [1,7,0,9,0,4,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280291⟩, True.intro⟩, step280292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192135 : Forces 13 101 12 [1,7,0,9,0,4,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step120619 : Forces 13 101 11 [1,7,0,9,0,4,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192132⟩, True.intro⟩, step192133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192134⟩, step192135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192136 : Forces 13 101 12 [1,7,0,9,0,4,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280294 : Forces 13 101 13 [1,7,11,9,0,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280295 : Forces 13 101 13 [1,7,11,9,12,4,0,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280296 : Forces 13 101 13 [1,7,11,9,0,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280297 : Forces 13 101 13 [1,7,11,9,0,4,0,6,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step192137 : Forces 13 101 12 [1,7,11,9,0,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280295⟩, True.intro⟩, step280296⟩, True.intro⟩, True.intro⟩, step280297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280298 : Forces 13 101 13 [1,7,0,9,11,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280299 : Forces 13 101 13 [1,7,12,9,11,4,0,6,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step280300 : Forces 13 101 13 [1,7,0,9,11,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280301 : Forces 13 101 13 [1,7,0,9,11,4,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step192138 : Forces 13 101 12 [1,7,0,9,11,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280300⟩, True.intro⟩, True.intro⟩, step280301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280302 : Forces 13 101 13 [1,7,0,9,0,4,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280303 : Forces 13 101 13 [1,7,12,9,0,4,11,6,10,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step280304 : Forces 13 101 13 [1,7,0,9,12,4,11,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280305 : Forces 13 101 13 [1,7,0,9,0,4,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192139 : Forces 13 101 12 [1,7,0,9,0,4,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280303⟩, True.intro⟩, step280304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192140 : Forces 13 101 12 [1,7,0,9,0,4,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120620 : Forces 13 101 11 [1,7,0,9,0,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step192136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192137⟩, True.intro⟩, step192138⟩, True.intro⟩, step192139⟩, True.intro⟩, True.intro⟩, step192140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192141 : Forces 13 101 12 [1,7,0,9,0,4,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363990 : Forces 13 101 14 [1,7,11,9,0,4,0,6,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step411586 : Forces 13 101 15 [1,7,11,9,13,4,0,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step411587 : Forces 13 101 15 [1,7,11,9,13,4,14,6,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step411588 : Forces 13 101 15 [1,7,11,9,13,4,0,6,14,10,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step363991 : Forces 13 101 14 [1,7,11,9,13,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step411586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411587⟩, True.intro⟩, step411588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363992 : Forces 13 101 14 [1,7,11,9,0,4,13,6,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363993 : Forces 13 101 14 [1,7,11,9,0,4,0,6,13,10,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step280306 : Forces 13 101 13 [1,7,11,9,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step363990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363991⟩, True.intro⟩, step363992⟩, True.intro⟩, step363993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192142 : Forces 13 101 12 [1,7,11,9,0,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280306
  decide +kernel

theorem step192143 : Forces 13 101 12 [1,7,0,9,11,4,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step192144 : Forces 13 101 12 [1,7,0,9,0,4,11,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192145 : Forces 13 101 12 [1,7,0,9,0,4,0,6,11,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120621 : Forces 13 101 11 [1,7,0,9,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step192141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192142⟩, True.intro⟩, step192143⟩, True.intro⟩, step192144⟩, True.intro⟩, step192145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65675 : Forces 13 101 10 [1,7,0,9,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120617⟩, True.intro⟩, step120618⟩, True.intro⟩, step120619⟩, True.intro⟩, step120620⟩, step120621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120622 : Forces 13 101 11 [1,7,0,0,9,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step192146 : Forces 13 101 12 [1,7,10,0,9,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280307 : Forces 13 101 13 [1,7,10,11,9,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280308 : Forces 13 101 13 [1,7,10,11,9,4,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280309 : Forces 13 101 13 [1,7,10,11,9,4,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280310 : Forces 13 101 13 [1,7,10,11,9,4,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192147 : Forces 13 101 12 [1,7,10,11,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280308⟩, True.intro⟩, step280309⟩, step280310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192148 : Forces 13 101 12 [1,7,10,0,9,4,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step192149 : Forces 13 101 12 [1,7,10,0,9,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192150 : Forces 13 101 12 [1,7,10,0,9,4,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120623 : Forces 13 101 11 [1,7,10,0,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192147⟩, True.intro⟩, True.intro⟩, step192148⟩, True.intro⟩, step192149⟩, step192150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192151 : Forces 13 101 12 [1,7,0,10,9,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step192152 : Forces 13 101 12 [1,7,11,10,9,4,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280311 : Forces 13 101 13 [1,7,0,10,9,4,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280312 : Forces 13 101 13 [1,7,12,10,9,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step280313 : Forces 13 101 13 [1,7,0,10,9,4,11,6,12,0,2,3] [] Required := by
  refine priced 9998 [(513,p 0x19314918a40c51c5a8c3c618830c2),(256,p 0xc98a48c5205a8e3c618830c2)] ?_
  decide +kernel

theorem step280314 : Forces 13 101 13 [1,7,0,10,9,4,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192153 : Forces 13 101 12 [1,7,0,10,9,4,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280313⟩, step280314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280315 : Forces 13 101 13 [1,7,0,10,9,4,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280316 : Forces 13 101 13 [1,7,12,10,9,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280317 : Forces 13 101 13 [1,7,0,10,9,4,12,6,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step280318 : Forces 13 101 13 [1,7,0,10,9,4,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192154 : Forces 13 101 12 [1,7,0,10,9,4,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280317⟩, True.intro⟩, True.intro⟩, step280318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192155 : Forces 13 101 12 [1,7,0,10,9,4,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120624 : Forces 13 101 11 [1,7,0,10,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192153⟩, True.intro⟩, step192154⟩, step192155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192156 : Forces 13 101 12 [1,7,0,0,9,4,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step280319 : Forces 13 101 13 [1,7,11,0,9,4,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step280320 : Forces 13 101 13 [1,7,11,12,9,4,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step280321 : Forces 13 101 13 [1,7,11,0,9,4,10,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280322 : Forces 13 101 13 [1,7,11,0,9,4,10,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192157 : Forces 13 101 12 [1,7,11,0,9,4,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280321⟩, step280322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192158 : Forces 13 101 12 [1,7,0,11,9,4,10,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step280323 : Forces 13 101 13 [1,7,0,0,9,4,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step280324 : Forces 13 101 13 [1,7,12,0,9,4,10,6,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step280325 : Forces 13 101 13 [1,7,0,12,9,4,10,6,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step280326 : Forces 13 101 13 [1,7,0,0,9,4,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192159 : Forces 13 101 12 [1,7,0,0,9,4,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280324⟩, step280325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192160 : Forces 13 101 12 [1,7,0,0,9,4,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step120625 : Forces 13 101 11 [1,7,0,0,9,4,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192157⟩, step192158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192159⟩, step192160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192161 : Forces 13 101 12 [1,7,0,0,9,4,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280327 : Forces 13 101 13 [1,7,11,0,9,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411589 : Forces 13 101 15 [1,7,11,12,9,4,0,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411590 : Forces 13 101 15 [1,7,11,12,9,4,14,6,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step411591 : Forces 13 101 15 [1,7,11,12,9,4,0,6,10,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363994 : Forces 13 101 14 [1,7,11,12,9,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step411589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411590⟩, True.intro⟩, True.intro⟩, step411591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280328 : Forces 13 101 13 [1,7,11,12,9,4,0,6,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363994
  decide +kernel

theorem step280329 : Forces 13 101 13 [1,7,11,0,9,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step435568 : Forces 13 101 16 [1,7,11,0,9,4,0,6,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435569 : Forces 13 101 16 [1,7,11,15,9,4,0,6,10,12,2,3] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step435570 : Forces 13 101 16 [1,7,11,0,9,4,15,6,10,12,2,3] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step411592 : Forces 13 101 15 [1,7,11,0,9,4,0,6,10,12,2,3] [] Required := by
  refine splitGap ?_ step435568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435569⟩, True.intro⟩, True.intro⟩, step435570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363995 : Forces 13 101 14 [1,7,11,0,9,4,0,6,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411592
  decide +kernel

theorem step280330 : Forces 13 101 13 [1,7,11,0,9,4,0,6,10,12,2,3] [] Required := by
  refine advance 4 6 ?_ step363995
  decide +kernel

theorem step192162 : Forces 13 101 12 [1,7,11,0,9,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280328⟩, True.intro⟩, True.intro⟩, step280329⟩, True.intro⟩, True.intro⟩, step280330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280331 : Forces 13 101 13 [1,7,0,11,9,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280332 : Forces 13 101 13 [1,7,12,11,9,4,0,6,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step280333 : Forces 13 101 13 [1,7,0,11,9,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280334 : Forces 13 101 13 [1,7,0,11,9,4,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step192163 : Forces 13 101 12 [1,7,0,11,9,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280333⟩, True.intro⟩, True.intro⟩, step280334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280335 : Forces 13 101 13 [1,7,0,0,9,4,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411593 : Forces 13 101 15 [1,7,12,0,9,4,11,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411594 : Forces 13 101 15 [1,7,12,14,9,4,11,6,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411595 : Forces 13 101 15 [1,7,12,0,9,4,11,6,10,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step363996 : Forces 13 101 14 [1,7,12,0,9,4,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step411593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280336 : Forces 13 101 13 [1,7,12,0,9,4,11,6,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363996
  decide +kernel

theorem step280337 : Forces 13 101 13 [1,7,0,12,9,4,11,6,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step280338 : Forces 13 101 13 [1,7,0,0,9,4,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192164 : Forces 13 101 12 [1,7,0,0,9,4,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280336⟩, step280337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192165 : Forces 13 101 12 [1,7,0,0,9,4,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120626 : Forces 13 101 11 [1,7,0,0,9,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step192161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192162⟩, step192163⟩, True.intro⟩, True.intro⟩, step192164⟩, True.intro⟩, True.intro⟩, step192165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192166 : Forces 13 101 12 [1,7,0,0,9,4,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step411596 : Forces 13 101 15 [1,7,11,0,9,4,0,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445677 : Forces 13 101 17 [1,7,11,14,9,4,0,6,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449550 : Forces 13 101 18 [1,7,11,14,9,4,16,6,0,10,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449551 : Forces 13 101 18 [1,7,11,14,9,4,16,6,17,10,2,3] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step445678 : Forces 13 101 17 [1,7,11,14,9,4,16,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step449550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445679 : Forces 13 101 17 [1,7,11,14,9,4,0,6,16,10,2,3] [] Required := by
  refine collision 2 5 7 11 34 ?_
  decide +kernel

theorem step435571 : Forces 13 101 16 [1,7,11,14,9,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step445677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445678⟩, True.intro⟩, step445679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411597 : Forces 13 101 15 [1,7,11,14,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435571
  decide +kernel

theorem step411598 : Forces 13 101 15 [1,7,11,0,9,4,14,6,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step445680 : Forces 13 101 17 [1,7,11,0,9,4,0,6,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445681 : Forces 13 101 17 [1,7,11,16,9,4,0,6,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step445682 : Forces 13 101 17 [1,7,11,0,9,4,16,6,14,10,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step435572 : Forces 13 101 16 [1,7,11,0,9,4,0,6,14,10,2,3] [] Required := by
  refine splitGap ?_ step445680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445681⟩, True.intro⟩, True.intro⟩, step445682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411599 : Forces 13 101 15 [1,7,11,0,9,4,0,6,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435572
  decide +kernel

theorem step363997 : Forces 13 101 14 [1,7,11,0,9,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step411596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411597⟩, True.intro⟩, True.intro⟩, step411598⟩, True.intro⟩, step411599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280339 : Forces 13 101 13 [1,7,11,0,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step363997
  decide +kernel

theorem step192167 : Forces 13 101 12 [1,7,11,0,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280339
  decide +kernel

theorem step411600 : Forces 13 101 15 [1,7,0,11,9,4,0,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step445683 : Forces 13 101 17 [1,7,14,11,9,4,0,6,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445684 : Forces 13 101 17 [1,7,14,11,9,4,16,6,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step445685 : Forces 13 101 17 [1,7,14,11,9,4,0,6,16,10,2,3] [] Required := by
  refine collision 2 5 7 11 34 ?_
  decide +kernel

theorem step435573 : Forces 13 101 16 [1,7,14,11,9,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step445683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445684⟩, True.intro⟩, step445685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411601 : Forces 13 101 15 [1,7,14,11,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435573
  decide +kernel

theorem step411602 : Forces 13 101 15 [1,7,0,11,9,4,14,6,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step411603 : Forces 13 101 15 [1,7,0,11,9,4,0,6,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step363998 : Forces 13 101 14 [1,7,0,11,9,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step411600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411602⟩, True.intro⟩, step411603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280340 : Forces 13 101 13 [1,7,0,11,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step363998
  decide +kernel

theorem step192168 : Forces 13 101 12 [1,7,0,11,9,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280340
  decide +kernel

theorem step192169 : Forces 13 101 12 [1,7,0,0,9,4,11,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192170 : Forces 13 101 12 [1,7,0,0,9,4,0,6,11,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step120627 : Forces 13 101 11 [1,7,0,0,9,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step192166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192167⟩, step192168⟩, True.intro⟩, True.intro⟩, step192169⟩, True.intro⟩, step192170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65676 : Forces 13 101 10 [1,7,0,0,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120623⟩, step120624⟩, True.intro⟩, True.intro⟩, step120625⟩, True.intro⟩, step120626⟩, step120627⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
