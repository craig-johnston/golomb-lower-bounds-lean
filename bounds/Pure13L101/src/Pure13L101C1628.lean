import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42678 : Forces 13 101 9 [1,0,0,0,0,4,6,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step230234 : Forces 13 101 12 [1,8,0,0,0,4,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step324250 : Forces 13 101 13 [1,8,11,0,0,4,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391287 : Forces 13 101 14 [1,8,11,12,0,4,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391288 : Forces 13 101 14 [1,8,11,12,13,4,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391289 : Forces 13 101 14 [1,8,11,12,0,4,6,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391290 : Forces 13 101 14 [1,8,11,12,0,4,6,0,7,13,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step324251 : Forces 13 101 13 [1,8,11,12,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391288⟩, True.intro⟩, True.intro⟩, step391289⟩, True.intro⟩, step391290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391291 : Forces 13 101 14 [1,8,11,0,12,4,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426596 : Forces 13 101 15 [1,8,11,13,12,4,6,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426597 : Forces 13 101 15 [1,8,11,13,12,4,6,14,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426598 : Forces 13 101 15 [1,8,11,13,12,4,6,0,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391292 : Forces 13 101 14 [1,8,11,13,12,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step426596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426597⟩, True.intro⟩, step426598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391293 : Forces 13 101 14 [1,8,11,0,12,4,6,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391294 : Forces 13 101 14 [1,8,11,0,12,4,6,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324252 : Forces 13 101 13 [1,8,11,0,12,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391293⟩, True.intro⟩, step391294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324253 : Forces 13 101 13 [1,8,11,0,0,4,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step324254 : Forces 13 101 13 [1,8,11,0,0,4,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step230235 : Forces 13 101 12 [1,8,11,0,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324251⟩, step324252⟩, True.intro⟩, True.intro⟩, step324253⟩, True.intro⟩, step324254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324255 : Forces 13 101 13 [1,8,0,11,0,4,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391295 : Forces 13 101 14 [1,8,12,11,0,4,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391296 : Forces 13 101 14 [1,8,12,11,13,4,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391297 : Forces 13 101 14 [1,8,12,11,0,4,6,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step391298 : Forces 13 101 14 [1,8,12,11,0,4,6,0,7,13,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step324256 : Forces 13 101 13 [1,8,12,11,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391296⟩, True.intro⟩, True.intro⟩, step391297⟩, True.intro⟩, step391298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391299 : Forces 13 101 14 [1,8,0,11,12,4,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391300 : Forces 13 101 14 [1,8,13,11,12,4,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step391301 : Forces 13 101 14 [1,8,0,11,12,4,6,13,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391302 : Forces 13 101 14 [1,8,0,11,12,4,6,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324257 : Forces 13 101 13 [1,8,0,11,12,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391301⟩, True.intro⟩, step391302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391303 : Forces 13 101 14 [1,8,0,11,0,4,6,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391304 : Forces 13 101 14 [1,8,13,11,0,4,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step426599 : Forces 13 101 15 [1,8,0,11,13,4,6,12,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426600 : Forces 13 101 15 [1,8,14,11,13,4,6,12,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step426601 : Forces 13 101 15 [1,8,0,11,13,4,6,12,7,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391305 : Forces 13 101 14 [1,8,0,11,13,4,6,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step426599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391306 : Forces 13 101 14 [1,8,0,11,0,4,6,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324258 : Forces 13 101 13 [1,8,0,11,0,4,6,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step391303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391304⟩, True.intro⟩, step391305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391307 : Forces 13 101 14 [1,8,0,11,0,4,6,0,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391308 : Forces 13 101 14 [1,8,13,11,0,4,6,0,7,12,3,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step391309 : Forces 13 101 14 [1,8,0,11,13,4,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391310 : Forces 13 101 14 [1,8,0,11,0,4,6,13,7,12,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step324259 : Forces 13 101 13 [1,8,0,11,0,4,6,0,7,12,3,2] [] Required := by
  refine splitGap ?_ step391307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391308⟩, True.intro⟩, step391309⟩, True.intro⟩, True.intro⟩, step391310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230236 : Forces 13 101 12 [1,8,0,11,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324256⟩, True.intro⟩, step324257⟩, True.intro⟩, True.intro⟩, step324258⟩, True.intro⟩, step324259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324260 : Forces 13 101 13 [1,8,0,0,11,4,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324261 : Forces 13 101 13 [1,8,12,0,11,4,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step391311 : Forces 13 101 14 [1,8,0,12,11,4,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391312 : Forces 13 101 14 [1,8,13,12,11,4,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391313 : Forces 13 101 14 [1,8,0,12,11,4,6,13,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391314 : Forces 13 101 14 [1,8,0,12,11,4,6,0,7,13,3,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step324262 : Forces 13 101 13 [1,8,0,12,11,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391313⟩, True.intro⟩, step391314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391315 : Forces 13 101 14 [1,8,0,0,11,4,6,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391316 : Forces 13 101 14 [1,8,13,0,11,4,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step426602 : Forces 13 101 15 [1,8,0,13,11,4,6,12,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426603 : Forces 13 101 15 [1,8,14,13,11,4,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step426604 : Forces 13 101 15 [1,8,0,13,11,4,6,12,7,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391317 : Forces 13 101 14 [1,8,0,13,11,4,6,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step426602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391318 : Forces 13 101 14 [1,8,0,0,11,4,6,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324263 : Forces 13 101 13 [1,8,0,0,11,4,6,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step391315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391316⟩, step391317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324264 : Forces 13 101 13 [1,8,0,0,11,4,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230237 : Forces 13 101 12 [1,8,0,0,11,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324261⟩, step324262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324263⟩, True.intro⟩, step324264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324265 : Forces 13 101 13 [1,8,0,0,0,4,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324266 : Forces 13 101 13 [1,8,12,0,0,4,6,11,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step391319 : Forces 13 101 14 [1,8,0,12,0,4,6,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391320 : Forces 13 101 14 [1,8,13,12,0,4,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step391321 : Forces 13 101 14 [1,8,0,12,13,4,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391322 : Forces 13 101 14 [1,8,0,12,0,4,6,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324267 : Forces 13 101 13 [1,8,0,12,0,4,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step391319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391320⟩, True.intro⟩, step391321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391323 : Forces 13 101 14 [1,8,0,0,12,4,6,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391324 : Forces 13 101 14 [1,8,13,0,12,4,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step426605 : Forces 13 101 15 [1,8,0,13,12,4,6,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426606 : Forces 13 101 15 [1,8,14,13,12,4,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step426607 : Forces 13 101 15 [1,8,0,13,12,4,6,11,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step391325 : Forces 13 101 14 [1,8,0,13,12,4,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step426605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391326 : Forces 13 101 14 [1,8,0,0,12,4,6,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324268 : Forces 13 101 13 [1,8,0,0,12,4,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step391323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391324⟩, step391325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324269 : Forces 13 101 13 [1,8,0,0,0,4,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230238 : Forces 13 101 12 [1,8,0,0,0,4,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step324265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324266⟩, step324267⟩, step324268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230239 : Forces 13 101 12 [1,8,0,0,0,4,6,0,7,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step150750 : Forces 13 101 11 [1,8,0,0,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230235⟩, step230236⟩, step230237⟩, True.intro⟩, True.intro⟩, step230238⟩, True.intro⟩, step230239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88458 : Forces 13 101 10 [1,8,0,0,0,4,6,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150750
  decide +kernel

theorem step42679 : Forces 13 101 9 [1,8,0,0,0,4,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88458
  decide +kernel

theorem step88459 : Forces 13 101 10 [1,0,8,0,0,4,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step88460 : Forces 13 101 10 [1,9,8,0,0,4,6,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88461 : Forces 13 101 10 [1,0,8,9,0,4,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step230240 : Forces 13 101 12 [1,0,8,0,9,4,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230241 : Forces 13 101 12 [1,11,8,0,9,4,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step230242 : Forces 13 101 12 [1,0,8,11,9,4,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step230243 : Forces 13 101 12 [1,0,8,0,9,4,6,11,7,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230244 : Forces 13 101 12 [1,0,8,0,9,4,6,0,7,11,3,2] [] Required := by
  refine priced 80 [(3,p 0x2a4a0e250610828f18830e1882),(5,p 0x13210710830f18830e1882),(12,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step150751 : Forces 13 101 11 [1,0,8,0,9,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230241⟩, True.intro⟩, step230242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230243⟩, True.intro⟩, step230244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88462 : Forces 13 101 10 [1,0,8,0,9,4,6,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150751
  decide +kernel

theorem step88463 : Forces 13 101 10 [1,0,8,0,0,4,6,9,7,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0x19314918a40c51c628c4d320831a3082),(732,p 0x3262923cd1083122082),(487,p 0x3252923cb10830e1882),(610,p 0xa1082)] ?_
  decide +kernel

theorem step88464 : Forces 13 101 10 [1,0,8,0,0,4,6,0,7,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42680 : Forces 13 101 9 [1,0,8,0,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88460⟩, True.intro⟩, step88461⟩, step88462⟩, True.intro⟩, True.intro⟩, step88463⟩, True.intro⟩, step88464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42681 : Forces 13 101 9 [1,0,0,8,0,4,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step88465 : Forces 13 101 10 [1,0,0,0,8,4,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step88466 : Forces 13 101 10 [1,9,0,0,8,4,6,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step230245 : Forces 13 101 12 [1,0,9,0,8,4,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230246 : Forces 13 101 12 [1,11,9,0,8,4,6,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step230247 : Forces 13 101 12 [1,0,9,11,8,4,6,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step230248 : Forces 13 101 12 [1,0,9,0,8,4,6,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step230249 : Forces 13 101 12 [1,0,9,0,8,4,6,0,7,11,3,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step150752 : Forces 13 101 11 [1,0,9,0,8,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230246⟩, True.intro⟩, step230247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230248⟩, True.intro⟩, step230249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88467 : Forces 13 101 10 [1,0,9,0,8,4,6,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150752
  decide +kernel

theorem step88468 : Forces 13 101 10 [1,0,0,9,8,4,6,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step88469 : Forces 13 101 10 [1,0,0,0,8,4,6,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step88470 : Forces 13 101 10 [1,0,0,0,8,4,6,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42682 : Forces 13 101 9 [1,0,0,0,8,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88466⟩, step88467⟩, step88468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88469⟩, True.intro⟩, step88470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42683 : Forces 13 101 9 [1,0,0,0,0,4,6,8,7,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40a51c99e6922082),(769,p 0x64c52479a4922082),(384,p 0x64a52479648e1882),(770,p 0x59238a1082)] ?_
  decide +kernel

theorem step42684 : Forces 13 101 9 [1,0,0,0,0,4,6,0,7,8,3,2] [] Required := by
  refine priced 16 [(2,p 0xa90838841879a48e1882),(1,p 0x44841c69248a1082),(1,p 0x44841c69238a1082),(1,p 0x44841c59238a1082),(1,p 0x59238a1082),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step19218 : Forces 13 101 8 [1,0,0,0,0,4,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42679⟩, step42680⟩, step42681⟩, step42682⟩, True.intro⟩, True.intro⟩, step42683⟩, True.intro⟩, step42684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19219 : Forces 13 101 8 [1,0,0,0,0,4,6,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step19220 : Forces 13 101 8 [1,0,0,0,0,4,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step88471 : Forces 13 101 10 [1,7,0,0,0,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150753 : Forces 13 101 11 [1,7,9,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step230250 : Forces 13 101 12 [1,7,9,10,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step324270 : Forces 13 101 13 [1,7,9,10,11,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step324271 : Forces 13 101 13 [1,7,9,10,11,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324272 : Forces 13 101 13 [1,7,9,10,11,4,0,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324273 : Forces 13 101 13 [1,7,9,10,11,4,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230251 : Forces 13 101 12 [1,7,9,10,11,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324271⟩, True.intro⟩, step324272⟩, step324273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230252 : Forces 13 101 12 [1,7,9,10,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step230253 : Forces 13 101 12 [1,7,9,10,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230254 : Forces 13 101 12 [1,7,9,10,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150754 : Forces 13 101 11 [1,7,9,10,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230251⟩, True.intro⟩, step230252⟩, True.intro⟩, step230253⟩, step230254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230255 : Forces 13 101 12 [1,7,9,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324274 : Forces 13 101 13 [1,7,9,11,10,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step324275 : Forces 13 101 13 [1,7,9,11,10,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324276 : Forces 13 101 13 [1,7,9,11,10,4,0,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324277 : Forces 13 101 13 [1,7,9,11,10,4,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230256 : Forces 13 101 12 [1,7,9,11,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324275⟩, True.intro⟩, step324276⟩, step324277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230257 : Forces 13 101 12 [1,7,9,0,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step230258 : Forces 13 101 12 [1,7,9,0,10,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230259 : Forces 13 101 12 [1,7,9,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150755 : Forces 13 101 11 [1,7,9,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230256⟩, True.intro⟩, True.intro⟩, step230257⟩, True.intro⟩, step230258⟩, step230259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150756 : Forces 13 101 11 [1,7,9,0,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step150757 : Forces 13 101 11 [1,7,9,0,0,4,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step230260 : Forces 13 101 12 [1,7,9,0,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step324278 : Forces 13 101 13 [1,7,9,11,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step324279 : Forces 13 101 13 [1,7,9,11,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324280 : Forces 13 101 13 [1,7,9,11,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324281 : Forces 13 101 13 [1,7,9,11,0,4,0,6,12,10,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step230261 : Forces 13 101 12 [1,7,9,11,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step324278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324279⟩, True.intro⟩, step324280⟩, True.intro⟩, step324281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230262 : Forces 13 101 12 [1,7,9,0,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step230263 : Forces 13 101 12 [1,7,9,0,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230264 : Forces 13 101 12 [1,7,9,0,0,4,0,6,11,10,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150758 : Forces 13 101 11 [1,7,9,0,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step230260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230261⟩, step230262⟩, True.intro⟩, step230263⟩, True.intro⟩, step230264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88472 : Forces 13 101 10 [1,7,9,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150754⟩, step150755⟩, True.intro⟩, step150756⟩, True.intro⟩, step150757⟩, step150758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150759 : Forces 13 101 11 [1,7,0,9,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230265 : Forces 13 101 12 [1,7,10,9,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step324282 : Forces 13 101 13 [1,7,10,9,11,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step324283 : Forces 13 101 13 [1,7,10,9,11,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324284 : Forces 13 101 13 [1,7,10,9,11,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324285 : Forces 13 101 13 [1,7,10,9,11,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230266 : Forces 13 101 12 [1,7,10,9,11,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324283⟩, True.intro⟩, step324284⟩, step324285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230267 : Forces 13 101 12 [1,7,10,9,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step230268 : Forces 13 101 12 [1,7,10,9,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step324286 : Forces 13 101 13 [1,7,10,9,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step324287 : Forces 13 101 13 [1,7,10,9,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step324288 : Forces 13 101 13 [1,7,10,9,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step324289 : Forces 13 101 13 [1,7,10,9,0,4,0,6,12,11,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step230269 : Forces 13 101 12 [1,7,10,9,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step324286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324287⟩, True.intro⟩, step324288⟩, True.intro⟩, step324289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150760 : Forces 13 101 11 [1,7,10,9,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230266⟩, True.intro⟩, step230267⟩, True.intro⟩, step230268⟩, step230269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230270 : Forces 13 101 12 [1,7,0,9,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step230271 : Forces 13 101 12 [1,7,11,9,10,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324290 : Forces 13 101 13 [1,7,0,9,10,4,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step324291 : Forces 13 101 13 [1,7,12,9,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step391327 : Forces 13 101 14 [1,7,0,9,10,4,11,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391328 : Forces 13 101 14 [1,7,13,9,10,4,11,6,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391329 : Forces 13 101 14 [1,7,0,9,10,4,11,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324292 : Forces 13 101 13 [1,7,0,9,10,4,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step391327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324293 : Forces 13 101 13 [1,7,0,9,10,4,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230272 : Forces 13 101 12 [1,7,0,9,10,4,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324292⟩, step324293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324294 : Forces 13 101 13 [1,7,0,9,10,4,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324295 : Forces 13 101 13 [1,7,12,9,10,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391330 : Forces 13 101 14 [1,7,0,9,10,4,12,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391331 : Forces 13 101 14 [1,7,13,9,10,4,12,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391332 : Forces 13 101 14 [1,7,0,9,10,4,12,6,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324296 : Forces 13 101 13 [1,7,0,9,10,4,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step391330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324297 : Forces 13 101 13 [1,7,0,9,10,4,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230273 : Forces 13 101 12 [1,7,0,9,10,4,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324296⟩, True.intro⟩, True.intro⟩, step324297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230274 : Forces 13 101 12 [1,7,0,9,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150761 : Forces 13 101 11 [1,7,0,9,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230272⟩, True.intro⟩, step230273⟩, step230274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230275 : Forces 13 101 12 [1,7,0,9,0,4,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step230276 : Forces 13 101 12 [1,7,11,9,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step230277 : Forces 13 101 12 [1,7,0,9,11,4,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step324298 : Forces 13 101 13 [1,7,0,9,0,4,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324299 : Forces 13 101 13 [1,7,12,9,0,4,10,6,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step324300 : Forces 13 101 13 [1,7,0,9,12,4,10,6,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step324301 : Forces 13 101 13 [1,7,0,9,0,4,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230278 : Forces 13 101 12 [1,7,0,9,0,4,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324299⟩, True.intro⟩, step324300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230279 : Forces 13 101 12 [1,7,0,9,0,4,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150762 : Forces 13 101 11 [1,7,0,9,0,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230276⟩, True.intro⟩, step230277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230278⟩, step230279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230280 : Forces 13 101 12 [1,7,0,9,0,4,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324302 : Forces 13 101 13 [1,7,11,9,0,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324303 : Forces 13 101 13 [1,7,11,9,12,4,0,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324304 : Forces 13 101 13 [1,7,11,9,0,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324305 : Forces 13 101 13 [1,7,11,9,0,4,0,6,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step230281 : Forces 13 101 12 [1,7,11,9,0,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324303⟩, True.intro⟩, step324304⟩, True.intro⟩, True.intro⟩, step324305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324306 : Forces 13 101 13 [1,7,0,9,11,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324307 : Forces 13 101 13 [1,7,12,9,11,4,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step324308 : Forces 13 101 13 [1,7,0,9,11,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324309 : Forces 13 101 13 [1,7,0,9,11,4,0,6,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230282 : Forces 13 101 12 [1,7,0,9,11,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324308⟩, True.intro⟩, True.intro⟩, step324309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324310 : Forces 13 101 13 [1,7,0,9,0,4,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324311 : Forces 13 101 13 [1,7,12,9,0,4,11,6,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step324312 : Forces 13 101 13 [1,7,0,9,12,4,11,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324313 : Forces 13 101 13 [1,7,0,9,0,4,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230283 : Forces 13 101 12 [1,7,0,9,0,4,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324311⟩, True.intro⟩, step324312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230284 : Forces 13 101 12 [1,7,0,9,0,4,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150763 : Forces 13 101 11 [1,7,0,9,0,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step230280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230281⟩, True.intro⟩, step230282⟩, True.intro⟩, step230283⟩, True.intro⟩, True.intro⟩, step230284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230285 : Forces 13 101 12 [1,7,0,9,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324314 : Forces 13 101 13 [1,7,11,9,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426608 : Forces 13 101 15 [1,7,11,9,12,4,0,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step426609 : Forces 13 101 15 [1,7,11,9,12,4,14,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step426610 : Forces 13 101 15 [1,7,11,9,12,4,0,6,14,10,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step391333 : Forces 13 101 14 [1,7,11,9,12,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step426608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426609⟩, True.intro⟩, step426610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324315 : Forces 13 101 13 [1,7,11,9,12,4,0,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391333
  decide +kernel

theorem step324316 : Forces 13 101 13 [1,7,11,9,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324317 : Forces 13 101 13 [1,7,11,9,0,4,0,6,12,10,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step230286 : Forces 13 101 12 [1,7,11,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step324314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324315⟩, True.intro⟩, step324316⟩, True.intro⟩, step324317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230287 : Forces 13 101 12 [1,7,0,9,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step230288 : Forces 13 101 12 [1,7,0,9,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230289 : Forces 13 101 12 [1,7,0,9,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150764 : Forces 13 101 11 [1,7,0,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step230285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230286⟩, True.intro⟩, step230287⟩, True.intro⟩, step230288⟩, True.intro⟩, step230289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88473 : Forces 13 101 10 [1,7,0,9,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150760⟩, True.intro⟩, step150761⟩, True.intro⟩, step150762⟩, True.intro⟩, step150763⟩, step150764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150765 : Forces 13 101 11 [1,7,0,0,9,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step230290 : Forces 13 101 12 [1,7,10,0,9,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324318 : Forces 13 101 13 [1,7,10,11,9,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step324319 : Forces 13 101 13 [1,7,10,11,9,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324320 : Forces 13 101 13 [1,7,10,11,9,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324321 : Forces 13 101 13 [1,7,10,11,9,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230291 : Forces 13 101 12 [1,7,10,11,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324319⟩, True.intro⟩, step324320⟩, step324321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230292 : Forces 13 101 12 [1,7,10,0,9,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step230293 : Forces 13 101 12 [1,7,10,0,9,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step324322 : Forces 13 101 13 [1,7,10,0,9,4,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442341 : Forces 13 101 16 [1,7,10,12,9,4,0,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442342 : Forces 13 101 16 [1,7,10,12,9,4,15,6,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step442343 : Forces 13 101 16 [1,7,10,12,9,4,0,6,15,11,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step426611 : Forces 13 101 15 [1,7,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442342⟩, True.intro⟩, step442343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391334 : Forces 13 101 14 [1,7,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426611
  decide +kernel

theorem step324323 : Forces 13 101 13 [1,7,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step391334
  decide +kernel

theorem step324324 : Forces 13 101 13 [1,7,10,0,9,4,12,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step324325 : Forces 13 101 13 [1,7,10,0,9,4,0,6,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step230294 : Forces 13 101 12 [1,7,10,0,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step324322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324323⟩, True.intro⟩, True.intro⟩, step324324⟩, True.intro⟩, step324325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150766 : Forces 13 101 11 [1,7,10,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230291⟩, True.intro⟩, True.intro⟩, step230292⟩, True.intro⟩, step230293⟩, step230294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230295 : Forces 13 101 12 [1,7,0,10,9,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step230296 : Forces 13 101 12 [1,7,11,10,9,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324326 : Forces 13 101 13 [1,7,0,10,9,4,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step324327 : Forces 13 101 13 [1,7,12,10,9,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step426612 : Forces 13 101 15 [1,7,0,10,9,4,11,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426613 : Forces 13 101 15 [1,7,14,10,9,4,11,6,12,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step426614 : Forces 13 101 15 [1,7,0,10,9,4,11,6,12,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391335 : Forces 13 101 14 [1,7,0,10,9,4,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step426612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324328 : Forces 13 101 13 [1,7,0,10,9,4,11,6,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391335
  decide +kernel

theorem step324329 : Forces 13 101 13 [1,7,0,10,9,4,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230297 : Forces 13 101 12 [1,7,0,10,9,4,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324328⟩, step324329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324330 : Forces 13 101 13 [1,7,0,10,9,4,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324331 : Forces 13 101 13 [1,7,12,10,9,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step426615 : Forces 13 101 15 [1,7,0,10,9,4,12,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426616 : Forces 13 101 15 [1,7,14,10,9,4,12,6,11,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step426617 : Forces 13 101 15 [1,7,0,10,9,4,12,6,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391336 : Forces 13 101 14 [1,7,0,10,9,4,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step426615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324332 : Forces 13 101 13 [1,7,0,10,9,4,12,6,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391336
  decide +kernel

theorem step324333 : Forces 13 101 13 [1,7,0,10,9,4,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230298 : Forces 13 101 12 [1,7,0,10,9,4,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324332⟩, True.intro⟩, True.intro⟩, step324333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324334 : Forces 13 101 13 [1,7,0,10,9,4,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step324335 : Forces 13 101 13 [1,7,12,10,9,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324336 : Forces 13 101 13 [1,7,0,10,9,4,12,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step324337 : Forces 13 101 13 [1,7,0,10,9,4,0,6,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step230299 : Forces 13 101 12 [1,7,0,10,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step324334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324336⟩, True.intro⟩, step324337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150767 : Forces 13 101 11 [1,7,0,10,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230297⟩, True.intro⟩, step230298⟩, step230299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230300 : Forces 13 101 12 [1,7,0,0,9,4,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step324338 : Forces 13 101 13 [1,7,11,0,9,4,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step324339 : Forces 13 101 13 [1,7,11,12,9,4,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step324340 : Forces 13 101 13 [1,7,11,0,9,4,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324341 : Forces 13 101 13 [1,7,11,0,9,4,10,6,0,12,3,2] [] Required := by
  refine priced 9999 [(714,p 0x32625025271a2906),(2857,p 0x94a42908),(715,p 0x94a42108)] ?_
  decide +kernel

theorem step230301 : Forces 13 101 12 [1,7,11,0,9,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324340⟩, step324341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230302 : Forces 13 101 12 [1,7,0,11,9,4,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step324342 : Forces 13 101 13 [1,7,0,0,9,4,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324343 : Forces 13 101 13 [1,7,12,0,9,4,10,6,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step442344 : Forces 13 101 16 [1,7,0,12,9,4,10,6,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442345 : Forces 13 101 16 [1,7,15,12,9,4,10,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step442346 : Forces 13 101 16 [1,7,0,12,9,4,10,6,11,15,3,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step426618 : Forces 13 101 15 [1,7,0,12,9,4,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step442344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391337 : Forces 13 101 14 [1,7,0,12,9,4,10,6,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426618
  decide +kernel

theorem step324344 : Forces 13 101 13 [1,7,0,12,9,4,10,6,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391337
  decide +kernel

theorem step324345 : Forces 13 101 13 [1,7,0,0,9,4,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230303 : Forces 13 101 12 [1,7,0,0,9,4,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324343⟩, step324344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230304 : Forces 13 101 12 [1,7,0,0,9,4,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150768 : Forces 13 101 11 [1,7,0,0,9,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230301⟩, step230302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230303⟩, step230304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230305 : Forces 13 101 12 [1,7,0,0,9,4,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324346 : Forces 13 101 13 [1,7,11,0,9,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426619 : Forces 13 101 15 [1,7,11,12,9,4,0,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426620 : Forces 13 101 15 [1,7,11,12,9,4,14,6,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step426621 : Forces 13 101 15 [1,7,11,12,9,4,0,6,10,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391338 : Forces 13 101 14 [1,7,11,12,9,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step426619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426620⟩, True.intro⟩, True.intro⟩, step426621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324347 : Forces 13 101 13 [1,7,11,12,9,4,0,6,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391338
  decide +kernel

theorem step324348 : Forces 13 101 13 [1,7,11,0,9,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step426622 : Forces 13 101 15 [1,7,11,0,9,4,0,6,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step426623 : Forces 13 101 15 [1,7,11,14,9,4,0,6,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step426624 : Forces 13 101 15 [1,7,11,0,9,4,14,6,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step391339 : Forces 13 101 14 [1,7,11,0,9,4,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step426622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426623⟩, True.intro⟩, True.intro⟩, step426624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324349 : Forces 13 101 13 [1,7,11,0,9,4,0,6,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step391339
  decide +kernel

theorem step230306 : Forces 13 101 12 [1,7,11,0,9,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324347⟩, True.intro⟩, True.intro⟩, step324348⟩, True.intro⟩, True.intro⟩, step324349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324350 : Forces 13 101 13 [1,7,0,11,9,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324351 : Forces 13 101 13 [1,7,12,11,9,4,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step324352 : Forces 13 101 13 [1,7,0,11,9,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step426625 : Forces 13 101 15 [1,7,0,11,9,4,0,6,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426626 : Forces 13 101 15 [1,7,14,11,9,4,0,6,10,12,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step426627 : Forces 13 101 15 [1,7,0,11,9,4,14,6,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step391340 : Forces 13 101 14 [1,7,0,11,9,4,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step426625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324353 : Forces 13 101 13 [1,7,0,11,9,4,0,6,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step391340
  decide +kernel

theorem step230307 : Forces 13 101 12 [1,7,0,11,9,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324352⟩, True.intro⟩, True.intro⟩, step324353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324354 : Forces 13 101 13 [1,7,0,0,9,4,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426628 : Forces 13 101 15 [1,7,12,0,9,4,11,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426629 : Forces 13 101 15 [1,7,12,14,9,4,11,6,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426630 : Forces 13 101 15 [1,7,12,0,9,4,11,6,10,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391341 : Forces 13 101 14 [1,7,12,0,9,4,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step426628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324355 : Forces 13 101 13 [1,7,12,0,9,4,11,6,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391341
  decide +kernel

theorem step324356 : Forces 13 101 13 [1,7,0,12,9,4,11,6,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step324357 : Forces 13 101 13 [1,7,0,0,9,4,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230308 : Forces 13 101 12 [1,7,0,0,9,4,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324355⟩, step324356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230309 : Forces 13 101 12 [1,7,0,0,9,4,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150769 : Forces 13 101 11 [1,7,0,0,9,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step230305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230306⟩, step230307⟩, True.intro⟩, True.intro⟩, step230308⟩, True.intro⟩, True.intro⟩, step230309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150770 : Forces 13 101 11 [1,7,0,0,9,4,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88474 : Forces 13 101 10 [1,7,0,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150766⟩, step150767⟩, True.intro⟩, True.intro⟩, step150768⟩, True.intro⟩, step150769⟩, step150770⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
