import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step129916 : Forces 13 101 11 [1,3,0,0,0,9,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204949 : Forces 13 101 12 [1,3,10,0,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step296102 : Forces 13 101 13 [1,3,10,11,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step296103 : Forces 13 101 13 [1,3,10,11,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step296104 : Forces 13 101 13 [1,3,10,11,0,9,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step296105 : Forces 13 101 13 [1,3,10,11,0,9,7,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204950 : Forces 13 101 12 [1,3,10,11,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296103⟩, True.intro⟩, True.intro⟩, step296104⟩, True.intro⟩, step296105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296106 : Forces 13 101 13 [1,3,10,0,11,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437256 : Forces 13 101 16 [1,3,10,12,11,9,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437257 : Forces 13 101 16 [1,3,10,12,11,9,7,15,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step437258 : Forces 13 101 16 [1,3,10,12,11,9,7,0,5,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step416248 : Forces 13 101 15 [1,3,10,12,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437257⟩, True.intro⟩, step437258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373326 : Forces 13 101 14 [1,3,10,12,11,9,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416248
  decide +kernel

theorem step296107 : Forces 13 101 13 [1,3,10,12,11,9,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373326
  decide +kernel

theorem step437259 : Forces 13 101 16 [1,3,10,0,11,9,7,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437260 : Forces 13 101 16 [1,3,10,15,11,9,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step437261 : Forces 13 101 16 [1,3,10,0,11,9,7,12,5,15,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step416249 : Forces 13 101 15 [1,3,10,0,11,9,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373327 : Forces 13 101 14 [1,3,10,0,11,9,7,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416249
  decide +kernel

theorem step296108 : Forces 13 101 13 [1,3,10,0,11,9,7,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373327
  decide +kernel

theorem step296109 : Forces 13 101 13 [1,3,10,0,11,9,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204951 : Forces 13 101 12 [1,3,10,0,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296108⟩, True.intro⟩, step296109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204952 : Forces 13 101 12 [1,3,10,0,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204953 : Forces 13 101 12 [1,3,10,0,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129917 : Forces 13 101 11 [1,3,10,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204950⟩, step204951⟩, True.intro⟩, True.intro⟩, step204952⟩, True.intro⟩, step204953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204954 : Forces 13 101 12 [1,3,0,10,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step296110 : Forces 13 101 13 [1,3,11,10,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step296111 : Forces 13 101 13 [1,3,11,10,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step296112 : Forces 13 101 13 [1,3,11,10,0,9,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step296113 : Forces 13 101 13 [1,3,11,10,0,9,7,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204955 : Forces 13 101 12 [1,3,11,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296111⟩, True.intro⟩, True.intro⟩, step296112⟩, True.intro⟩, step296113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296114 : Forces 13 101 13 [1,3,0,10,11,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step296115 : Forces 13 101 13 [1,3,12,10,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step373328 : Forces 13 101 14 [1,3,0,10,11,9,7,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373329 : Forces 13 101 14 [1,3,13,10,11,9,7,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step373330 : Forces 13 101 14 [1,3,0,10,11,9,7,12,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296116 : Forces 13 101 13 [1,3,0,10,11,9,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step373328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296117 : Forces 13 101 13 [1,3,0,10,11,9,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204956 : Forces 13 101 12 [1,3,0,10,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296116⟩, True.intro⟩, step296117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204957 : Forces 13 101 12 [1,3,0,10,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204958 : Forces 13 101 12 [1,3,0,10,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129918 : Forces 13 101 11 [1,3,0,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204955⟩, True.intro⟩, step204956⟩, True.intro⟩, True.intro⟩, step204957⟩, True.intro⟩, step204958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204959 : Forces 13 101 12 [1,3,0,0,10,9,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step296118 : Forces 13 101 13 [1,3,11,0,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step296119 : Forces 13 101 13 [1,3,11,12,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step296120 : Forces 13 101 13 [1,3,11,0,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373331 : Forces 13 101 14 [1,3,11,0,10,9,7,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step373332 : Forces 13 101 14 [1,3,11,13,10,9,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step373333 : Forces 13 101 14 [1,3,11,0,10,9,7,13,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step296121 : Forces 13 101 13 [1,3,11,0,10,9,7,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step373331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204960 : Forces 13 101 12 [1,3,11,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296120⟩, True.intro⟩, step296121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296122 : Forces 13 101 13 [1,3,0,11,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step296123 : Forces 13 101 13 [1,3,12,11,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step296124 : Forces 13 101 13 [1,3,0,11,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373334 : Forces 13 101 14 [1,3,0,11,10,9,7,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373335 : Forces 13 101 14 [1,3,13,11,10,9,7,0,5,12,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step373336 : Forces 13 101 14 [1,3,0,11,10,9,7,13,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step296125 : Forces 13 101 13 [1,3,0,11,10,9,7,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step373334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204961 : Forces 13 101 12 [1,3,0,11,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296124⟩, True.intro⟩, step296125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204962 : Forces 13 101 12 [1,3,0,0,10,9,7,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204963 : Forces 13 101 12 [1,3,0,0,10,9,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129919 : Forces 13 101 11 [1,3,0,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204960⟩, step204961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204962⟩, True.intro⟩, step204963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204964 : Forces 13 101 12 [1,3,0,0,0,9,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204965 : Forces 13 101 12 [1,3,11,0,0,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step296126 : Forces 13 101 13 [1,3,0,11,0,9,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step296127 : Forces 13 101 13 [1,3,12,11,0,9,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373337 : Forces 13 101 14 [1,3,0,11,12,9,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373338 : Forces 13 101 14 [1,3,13,11,12,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373339 : Forces 13 101 14 [1,3,0,11,12,9,7,10,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step296128 : Forces 13 101 13 [1,3,0,11,12,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296129 : Forces 13 101 13 [1,3,0,11,0,9,7,10,5,12,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step204966 : Forces 13 101 12 [1,3,0,11,0,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296127⟩, True.intro⟩, step296128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296130 : Forces 13 101 13 [1,3,0,0,11,9,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step296131 : Forces 13 101 13 [1,3,12,0,11,9,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373340 : Forces 13 101 14 [1,3,0,12,11,9,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373341 : Forces 13 101 14 [1,3,13,12,11,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373342 : Forces 13 101 14 [1,3,0,12,11,9,7,10,5,13,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step296132 : Forces 13 101 13 [1,3,0,12,11,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296133 : Forces 13 101 13 [1,3,0,0,11,9,7,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204967 : Forces 13 101 12 [1,3,0,0,11,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296131⟩, step296132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204968 : Forces 13 101 12 [1,3,0,0,0,9,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129920 : Forces 13 101 11 [1,3,0,0,0,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204965⟩, step204966⟩, step204967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129921 : Forces 13 101 11 [1,3,0,0,0,9,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step71632 : Forces 13 101 10 [1,3,0,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129917⟩, step129918⟩, step129919⟩, True.intro⟩, True.intro⟩, step129920⟩, True.intro⟩, step129921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129922 : Forces 13 101 11 [1,3,0,0,0,0,7,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step129923 : Forces 13 101 11 [1,3,10,0,0,0,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step204969 : Forces 13 101 12 [1,3,0,10,0,0,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204970 : Forces 13 101 12 [1,3,11,10,0,0,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step204971 : Forces 13 101 12 [1,3,0,10,11,0,7,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step296134 : Forces 13 101 13 [1,3,0,10,0,11,7,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step296135 : Forces 13 101 13 [1,3,12,10,0,11,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step373343 : Forces 13 101 14 [1,3,0,10,12,11,7,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373344 : Forces 13 101 14 [1,3,13,10,12,11,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373345 : Forces 13 101 14 [1,3,0,10,12,11,7,9,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step296136 : Forces 13 101 13 [1,3,0,10,12,11,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296137 : Forces 13 101 13 [1,3,0,10,0,11,7,9,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204972 : Forces 13 101 12 [1,3,0,10,0,11,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step296134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296135⟩, True.intro⟩, step296136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204973 : Forces 13 101 12 [1,3,0,10,0,0,7,9,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129924 : Forces 13 101 11 [1,3,0,10,0,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204970⟩, True.intro⟩, step204971⟩, step204972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204974 : Forces 13 101 12 [1,3,0,0,10,0,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204975 : Forces 13 101 12 [1,3,11,0,10,0,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step204976 : Forces 13 101 12 [1,3,0,11,10,0,7,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step204977 : Forces 13 101 12 [1,3,0,0,10,11,7,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step204978 : Forces 13 101 12 [1,3,0,0,10,0,7,9,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129925 : Forces 13 101 11 [1,3,0,0,10,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204975⟩, step204976⟩, True.intro⟩, step204977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204979 : Forces 13 101 12 [1,3,0,0,0,10,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204980 : Forces 13 101 12 [1,3,11,0,0,10,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step296138 : Forces 13 101 13 [1,3,0,11,0,10,7,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step296139 : Forces 13 101 13 [1,3,12,11,0,10,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step373346 : Forces 13 101 14 [1,3,0,11,12,10,7,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373347 : Forces 13 101 14 [1,3,13,11,12,10,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373348 : Forces 13 101 14 [1,3,0,11,12,10,7,9,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step296140 : Forces 13 101 13 [1,3,0,11,12,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296141 : Forces 13 101 13 [1,3,0,11,0,10,7,9,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step204981 : Forces 13 101 12 [1,3,0,11,0,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step296138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296139⟩, True.intro⟩, step296140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204982 : Forces 13 101 12 [1,3,0,0,11,10,7,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step204983 : Forces 13 101 12 [1,3,0,0,0,10,7,9,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129926 : Forces 13 101 11 [1,3,0,0,0,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204980⟩, step204981⟩, step204982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129927 : Forces 13 101 11 [1,3,0,0,0,0,7,9,5,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step71633 : Forces 13 101 10 [1,3,0,0,0,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step129922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129923⟩, step129924⟩, step129925⟩, step129926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71634 : Forces 13 101 10 [1,3,0,0,0,0,7,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
