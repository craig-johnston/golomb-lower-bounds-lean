import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65356 : Forces 13 101 10 [1,6,0,0,0,4,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step120238 : Forces 13 101 11 [1,6,9,0,0,4,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step191433 : Forces 13 101 12 [1,6,9,10,0,4,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191434 : Forces 13 101 12 [1,6,9,10,11,4,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191435 : Forces 13 101 12 [1,6,9,10,0,4,8,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363286 : Forces 13 101 14 [1,6,9,10,0,4,8,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363287 : Forces 13 101 14 [1,6,9,10,13,4,8,0,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step363288 : Forces 13 101 14 [1,6,9,10,0,4,8,13,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step363289 : Forces 13 101 14 [1,6,9,10,0,4,8,0,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279383 : Forces 13 101 13 [1,6,9,10,0,4,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363287⟩, True.intro⟩, True.intro⟩, step363288⟩, True.intro⟩, step363289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191436 : Forces 13 101 12 [1,6,9,10,0,4,8,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279383
  decide +kernel

theorem step191437 : Forces 13 101 12 [1,6,9,10,0,4,8,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120239 : Forces 13 101 11 [1,6,9,10,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191434⟩, True.intro⟩, True.intro⟩, step191435⟩, step191436⟩, step191437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120240 : Forces 13 101 11 [1,6,9,0,10,4,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step191438 : Forces 13 101 12 [1,6,9,0,0,4,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step363290 : Forces 13 101 14 [1,6,9,11,0,4,8,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step363291 : Forces 13 101 14 [1,6,9,11,13,4,8,10,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step411257 : Forces 13 101 15 [1,6,9,11,0,4,8,10,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411258 : Forces 13 101 15 [1,6,9,11,14,4,8,10,13,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step411259 : Forces 13 101 15 [1,6,9,11,0,4,8,10,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363292 : Forces 13 101 14 [1,6,9,11,0,4,8,10,13,0,2,3] [] Required := by
  refine splitGap ?_ step411257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363293 : Forces 13 101 14 [1,6,9,11,0,4,8,10,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279384 : Forces 13 101 13 [1,6,9,11,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step363290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363292⟩, step363293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191439 : Forces 13 101 12 [1,6,9,11,0,4,8,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279384
  decide +kernel

theorem step191440 : Forces 13 101 12 [1,6,9,0,11,4,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step363294 : Forces 13 101 14 [1,6,9,0,0,4,8,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363295 : Forces 13 101 14 [1,6,9,13,0,4,8,10,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step411260 : Forces 13 101 15 [1,6,9,0,13,4,8,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411261 : Forces 13 101 15 [1,6,9,14,13,4,8,10,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step411262 : Forces 13 101 15 [1,6,9,0,13,4,8,10,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363296 : Forces 13 101 14 [1,6,9,0,13,4,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step411260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363297 : Forces 13 101 14 [1,6,9,0,0,4,8,10,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279385 : Forces 13 101 13 [1,6,9,0,0,4,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step363294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363295⟩, step363296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191441 : Forces 13 101 12 [1,6,9,0,0,4,8,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279385
  decide +kernel

theorem step191442 : Forces 13 101 12 [1,6,9,0,0,4,8,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120241 : Forces 13 101 11 [1,6,9,0,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191439⟩, step191440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191441⟩, step191442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191443 : Forces 13 101 12 [1,6,9,0,0,4,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363298 : Forces 13 101 14 [1,6,9,11,0,4,8,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411263 : Forces 13 101 15 [1,6,9,11,13,4,8,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411264 : Forces 13 101 15 [1,6,9,11,13,4,8,14,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step411265 : Forces 13 101 15 [1,6,9,11,13,4,8,0,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363299 : Forces 13 101 14 [1,6,9,11,13,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411264⟩, True.intro⟩, step411265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411266 : Forces 13 101 15 [1,6,9,11,0,4,8,13,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411267 : Forces 13 101 15 [1,6,9,11,14,4,8,13,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step411268 : Forces 13 101 15 [1,6,9,11,0,4,8,13,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363300 : Forces 13 101 14 [1,6,9,11,0,4,8,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step411266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363301 : Forces 13 101 14 [1,6,9,11,0,4,8,0,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279386 : Forces 13 101 13 [1,6,9,11,0,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363299⟩, True.intro⟩, True.intro⟩, step363300⟩, True.intro⟩, step363301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191444 : Forces 13 101 12 [1,6,9,11,0,4,8,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279386
  decide +kernel

theorem step191445 : Forces 13 101 12 [1,6,9,0,11,4,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step363302 : Forces 13 101 14 [1,6,9,0,0,4,8,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363303 : Forces 13 101 14 [1,6,9,13,0,4,8,11,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step411269 : Forces 13 101 15 [1,6,9,0,13,4,8,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411270 : Forces 13 101 15 [1,6,9,14,13,4,8,11,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step411271 : Forces 13 101 15 [1,6,9,0,13,4,8,11,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363304 : Forces 13 101 14 [1,6,9,0,13,4,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363305 : Forces 13 101 14 [1,6,9,0,0,4,8,11,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279387 : Forces 13 101 13 [1,6,9,0,0,4,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step363302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363303⟩, step363304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191446 : Forces 13 101 12 [1,6,9,0,0,4,8,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279387
  decide +kernel

theorem step191447 : Forces 13 101 12 [1,6,9,0,0,4,8,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120242 : Forces 13 101 11 [1,6,9,0,0,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191444⟩, step191445⟩, True.intro⟩, True.intro⟩, step191446⟩, True.intro⟩, step191447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120243 : Forces 13 101 11 [1,6,9,0,0,4,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65357 : Forces 13 101 10 [1,6,9,0,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120239⟩, step120240⟩, True.intro⟩, True.intro⟩, step120241⟩, step120242⟩, step120243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120244 : Forces 13 101 11 [1,6,0,9,0,4,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step191448 : Forces 13 101 12 [1,6,10,9,0,4,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191449 : Forces 13 101 12 [1,6,10,9,11,4,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step191450 : Forces 13 101 12 [1,6,10,9,0,4,8,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363306 : Forces 13 101 14 [1,6,10,9,0,4,8,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363307 : Forces 13 101 14 [1,6,10,9,13,4,8,0,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step363308 : Forces 13 101 14 [1,6,10,9,0,4,8,13,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step363309 : Forces 13 101 14 [1,6,10,9,0,4,8,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step279388 : Forces 13 101 13 [1,6,10,9,0,4,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363307⟩, True.intro⟩, True.intro⟩, step363308⟩, True.intro⟩, step363309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191451 : Forces 13 101 12 [1,6,10,9,0,4,8,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279388
  decide +kernel

theorem step191452 : Forces 13 101 12 [1,6,10,9,0,4,8,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120245 : Forces 13 101 11 [1,6,10,9,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191449⟩, True.intro⟩, True.intro⟩, step191450⟩, step191451⟩, step191452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191453 : Forces 13 101 12 [1,6,0,9,10,4,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191454 : Forces 13 101 12 [1,6,11,9,10,4,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step191455 : Forces 13 101 12 [1,6,0,9,10,4,8,11,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363310 : Forces 13 101 14 [1,6,0,9,10,4,8,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363311 : Forces 13 101 14 [1,6,13,9,10,4,8,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step435449 : Forces 13 101 16 [1,6,0,9,10,4,8,13,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435450 : Forces 13 101 16 [1,6,15,9,10,4,8,13,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435451 : Forces 13 101 16 [1,6,0,9,10,4,8,13,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step411272 : Forces 13 101 15 [1,6,0,9,10,4,8,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step435449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363312 : Forces 13 101 14 [1,6,0,9,10,4,8,13,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411272
  decide +kernel

theorem step445646 : Forces 13 101 17 [1,6,0,9,10,4,8,0,11,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445647 : Forces 13 101 17 [1,6,16,9,10,4,8,0,11,13,2,3] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step445648 : Forces 13 101 17 [1,6,0,9,10,4,8,16,11,13,2,3] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step435452 : Forces 13 101 16 [1,6,0,9,10,4,8,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step445646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411273 : Forces 13 101 15 [1,6,0,9,10,4,8,0,11,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435452
  decide +kernel

theorem step363313 : Forces 13 101 14 [1,6,0,9,10,4,8,0,11,13,2,3] [] Required := by
  refine advance 4 6 ?_ step411273
  decide +kernel

theorem step279389 : Forces 13 101 13 [1,6,0,9,10,4,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363312⟩, True.intro⟩, step363313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191456 : Forces 13 101 12 [1,6,0,9,10,4,8,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279389
  decide +kernel

theorem step191457 : Forces 13 101 12 [1,6,0,9,10,4,8,0,0,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x194c841c420c2c418820c2),(2857,p 0x264210),(1428,p 0x4210)] ?_
  decide +kernel

theorem step120246 : Forces 13 101 11 [1,6,0,9,10,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191455⟩, step191456⟩, step191457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191458 : Forces 13 101 12 [1,6,0,9,0,4,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191459 : Forces 13 101 12 [1,6,11,9,0,4,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step363314 : Forces 13 101 14 [1,6,0,9,11,4,8,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363315 : Forces 13 101 14 [1,6,13,9,11,4,8,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step363316 : Forces 13 101 14 [1,6,0,9,11,4,8,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363317 : Forces 13 101 14 [1,6,0,9,11,4,8,10,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279390 : Forces 13 101 13 [1,6,0,9,11,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step363314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363316⟩, step363317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191460 : Forces 13 101 12 [1,6,0,9,11,4,8,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279390
  decide +kernel

theorem step363318 : Forces 13 101 14 [1,6,0,9,0,4,8,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363319 : Forces 13 101 14 [1,6,13,9,0,4,8,10,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363320 : Forces 13 101 14 [1,6,0,9,13,4,8,10,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step363321 : Forces 13 101 14 [1,6,0,9,0,4,8,10,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279391 : Forces 13 101 13 [1,6,0,9,0,4,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step363318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363319⟩, True.intro⟩, step363320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191461 : Forces 13 101 12 [1,6,0,9,0,4,8,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279391
  decide +kernel

theorem step411274 : Forces 13 101 15 [1,6,0,9,0,4,8,10,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435453 : Forces 13 101 16 [1,6,14,9,0,4,8,10,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449532 : Forces 13 101 18 [1,6,14,9,15,4,8,10,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449533 : Forces 13 101 18 [1,6,14,9,15,4,8,10,17,11,2,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step445649 : Forces 13 101 17 [1,6,14,9,15,4,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step449532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435454 : Forces 13 101 16 [1,6,14,9,15,4,8,10,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445649
  decide +kernel

theorem step449534 : Forces 13 101 18 [1,6,14,9,0,4,8,10,15,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x111ca40a51852882942),(1,p 0x1e3148),(1,p 0x1a2948)] ?_
  decide +kernel

theorem step449535 : Forces 13 101 18 [1,6,14,9,17,4,8,10,15,11,2,3] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step445650 : Forces 13 101 17 [1,6,14,9,0,4,8,10,15,11,2,3] [] Required := by
  refine splitGap ?_ step449534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435455 : Forces 13 101 16 [1,6,14,9,0,4,8,10,15,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445650
  decide +kernel

theorem step411275 : Forces 13 101 15 [1,6,14,9,0,4,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step435453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411276 : Forces 13 101 15 [1,6,0,9,14,4,8,10,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step435456 : Forces 13 101 16 [1,6,0,9,0,4,8,10,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435457 : Forces 13 101 16 [1,6,15,9,0,4,8,10,14,11,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step435458 : Forces 13 101 16 [1,6,0,9,15,4,8,10,14,11,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step411277 : Forces 13 101 15 [1,6,0,9,0,4,8,10,14,11,2,3] [] Required := by
  refine splitGap ?_ step435456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435457⟩, True.intro⟩, step435458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363322 : Forces 13 101 14 [1,6,0,9,0,4,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step411274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411275⟩, True.intro⟩, step411276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279392 : Forces 13 101 13 [1,6,0,9,0,4,8,10,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363322
  decide +kernel

theorem step191462 : Forces 13 101 12 [1,6,0,9,0,4,8,10,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step279392
  decide +kernel

theorem step120247 : Forces 13 101 11 [1,6,0,9,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191459⟩, True.intro⟩, step191460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191461⟩, step191462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191463 : Forces 13 101 12 [1,6,0,9,0,4,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363323 : Forces 13 101 14 [1,6,11,9,0,4,8,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363324 : Forces 13 101 14 [1,6,11,9,13,4,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step411278 : Forces 13 101 15 [1,6,11,9,0,4,8,13,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411279 : Forces 13 101 15 [1,6,11,9,14,4,8,13,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step411280 : Forces 13 101 15 [1,6,11,9,0,4,8,13,10,14,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step363325 : Forces 13 101 14 [1,6,11,9,0,4,8,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step411278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363326 : Forces 13 101 14 [1,6,11,9,0,4,8,0,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279393 : Forces 13 101 13 [1,6,11,9,0,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363324⟩, True.intro⟩, True.intro⟩, step363325⟩, True.intro⟩, step363326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191464 : Forces 13 101 12 [1,6,11,9,0,4,8,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279393
  decide +kernel

theorem step363327 : Forces 13 101 14 [1,6,0,9,11,4,8,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363328 : Forces 13 101 14 [1,6,13,9,11,4,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step363329 : Forces 13 101 14 [1,6,0,9,11,4,8,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363330 : Forces 13 101 14 [1,6,0,9,11,4,8,0,10,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279394 : Forces 13 101 13 [1,6,0,9,11,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363329⟩, True.intro⟩, step363330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191465 : Forces 13 101 12 [1,6,0,9,11,4,8,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279394
  decide +kernel

theorem step363331 : Forces 13 101 14 [1,6,0,9,0,4,8,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363332 : Forces 13 101 14 [1,6,13,9,0,4,8,11,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step411281 : Forces 13 101 15 [1,6,0,9,13,4,8,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411282 : Forces 13 101 15 [1,6,14,9,13,4,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411283 : Forces 13 101 15 [1,6,0,9,13,4,8,11,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363333 : Forces 13 101 14 [1,6,0,9,13,4,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363334 : Forces 13 101 14 [1,6,0,9,0,4,8,11,10,13,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step279395 : Forces 13 101 13 [1,6,0,9,0,4,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step363331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363332⟩, True.intro⟩, step363333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191466 : Forces 13 101 12 [1,6,0,9,0,4,8,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279395
  decide +kernel

theorem step411284 : Forces 13 101 15 [1,6,0,9,0,4,8,0,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411285 : Forces 13 101 15 [1,6,14,9,0,4,8,0,10,11,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step411286 : Forces 13 101 15 [1,6,0,9,14,4,8,0,10,11,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step411287 : Forces 13 101 15 [1,6,0,9,0,4,8,14,10,11,2,3] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step363335 : Forces 13 101 14 [1,6,0,9,0,4,8,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step411284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411285⟩, True.intro⟩, step411286⟩, True.intro⟩, True.intro⟩, step411287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279396 : Forces 13 101 13 [1,6,0,9,0,4,8,0,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363335
  decide +kernel

theorem step191467 : Forces 13 101 12 [1,6,0,9,0,4,8,0,10,11,2,3] [] Required := by
  refine advance 5 7 ?_ step279396
  decide +kernel

theorem step120248 : Forces 13 101 11 [1,6,0,9,0,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191464⟩, True.intro⟩, step191465⟩, True.intro⟩, True.intro⟩, step191466⟩, True.intro⟩, step191467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120249 : Forces 13 101 11 [1,6,0,9,0,4,8,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65358 : Forces 13 101 10 [1,6,0,9,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120245⟩, True.intro⟩, step120246⟩, True.intro⟩, True.intro⟩, step120247⟩, step120248⟩, step120249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120250 : Forces 13 101 11 [1,6,0,0,9,4,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step120251 : Forces 13 101 11 [1,6,10,0,9,4,8,0,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step191468 : Forces 13 101 12 [1,6,0,10,9,4,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191469 : Forces 13 101 12 [1,6,11,10,9,4,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step191470 : Forces 13 101 12 [1,6,0,10,9,4,8,11,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step411288 : Forces 13 101 15 [1,6,0,10,9,4,8,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411289 : Forces 13 101 15 [1,6,14,10,9,4,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step435459 : Forces 13 101 16 [1,6,0,10,9,4,8,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435460 : Forces 13 101 16 [1,6,15,10,9,4,8,14,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step435461 : Forces 13 101 16 [1,6,0,10,9,4,8,14,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step411290 : Forces 13 101 15 [1,6,0,10,9,4,8,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411291 : Forces 13 101 15 [1,6,0,10,9,4,8,0,11,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step363336 : Forces 13 101 14 [1,6,0,10,9,4,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411290⟩, True.intro⟩, step411291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279397 : Forces 13 101 13 [1,6,0,10,9,4,8,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363336
  decide +kernel

theorem step191471 : Forces 13 101 12 [1,6,0,10,9,4,8,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279397
  decide +kernel

theorem step191472 : Forces 13 101 12 [1,6,0,10,9,4,8,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120252 : Forces 13 101 11 [1,6,0,10,9,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191470⟩, step191471⟩, step191472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191473 : Forces 13 101 12 [1,6,0,0,9,4,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step191474 : Forces 13 101 12 [1,6,11,0,9,4,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step191475 : Forces 13 101 12 [1,6,0,11,9,4,8,10,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xca64a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step191476 : Forces 13 101 12 [1,6,0,0,9,4,8,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step191477 : Forces 13 101 12 [1,6,0,0,9,4,8,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120253 : Forces 13 101 11 [1,6,0,0,9,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191474⟩, step191475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191476⟩, step191477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191478 : Forces 13 101 12 [1,6,0,0,9,4,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411292 : Forces 13 101 15 [1,6,11,0,9,4,8,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435462 : Forces 13 101 16 [1,6,11,14,9,4,8,0,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435463 : Forces 13 101 16 [1,6,11,14,9,4,8,15,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step435464 : Forces 13 101 16 [1,6,11,14,9,4,8,0,10,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411293 : Forces 13 101 15 [1,6,11,14,9,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step435462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435463⟩, True.intro⟩, step435464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435465 : Forces 13 101 16 [1,6,11,0,9,4,8,14,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435466 : Forces 13 101 16 [1,6,11,15,9,4,8,14,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step435467 : Forces 13 101 16 [1,6,11,0,9,4,8,14,10,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411294 : Forces 13 101 15 [1,6,11,0,9,4,8,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step435465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411295 : Forces 13 101 15 [1,6,11,0,9,4,8,0,10,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step363337 : Forces 13 101 14 [1,6,11,0,9,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411294⟩, True.intro⟩, step411295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279398 : Forces 13 101 13 [1,6,11,0,9,4,8,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363337
  decide +kernel

theorem step191479 : Forces 13 101 12 [1,6,11,0,9,4,8,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279398
  decide +kernel

theorem step411296 : Forces 13 101 15 [1,6,0,11,9,4,8,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411297 : Forces 13 101 15 [1,6,14,11,9,4,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step411298 : Forces 13 101 15 [1,6,0,11,9,4,8,14,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step411299 : Forces 13 101 15 [1,6,0,11,9,4,8,0,10,14,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step363338 : Forces 13 101 14 [1,6,0,11,9,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411298⟩, True.intro⟩, step411299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279399 : Forces 13 101 13 [1,6,0,11,9,4,8,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363338
  decide +kernel

theorem step191480 : Forces 13 101 12 [1,6,0,11,9,4,8,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279399
  decide +kernel

theorem step191481 : Forces 13 101 12 [1,6,0,0,9,4,8,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step191482 : Forces 13 101 12 [1,6,0,0,9,4,8,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120254 : Forces 13 101 11 [1,6,0,0,9,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191479⟩, step191480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191481⟩, True.intro⟩, step191482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120255 : Forces 13 101 11 [1,6,0,0,9,4,8,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65359 : Forces 13 101 10 [1,6,0,0,9,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120251⟩, step120252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120253⟩, step120254⟩, step120255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120256 : Forces 13 101 11 [1,6,0,0,0,4,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step120257 : Forces 13 101 11 [1,6,10,0,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step191483 : Forces 13 101 12 [1,6,0,10,0,4,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191484 : Forces 13 101 12 [1,6,11,10,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step191485 : Forces 13 101 12 [1,6,0,10,11,4,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step363339 : Forces 13 101 14 [1,6,0,10,0,4,8,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363340 : Forces 13 101 14 [1,6,13,10,0,4,8,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363341 : Forces 13 101 14 [1,6,0,10,13,4,8,9,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step411300 : Forces 13 101 15 [1,6,0,10,0,4,8,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step411301 : Forces 13 101 15 [1,6,14,10,0,4,8,9,11,13,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step411302 : Forces 13 101 15 [1,6,0,10,14,4,8,9,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step363342 : Forces 13 101 14 [1,6,0,10,0,4,8,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step411300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411301⟩, True.intro⟩, step411302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279400 : Forces 13 101 13 [1,6,0,10,0,4,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363340⟩, True.intro⟩, step363341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191486 : Forces 13 101 12 [1,6,0,10,0,4,8,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279400
  decide +kernel

theorem step191487 : Forces 13 101 12 [1,6,0,10,0,4,8,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step120258 : Forces 13 101 11 [1,6,0,10,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191484⟩, True.intro⟩, step191485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191486⟩, step191487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191488 : Forces 13 101 12 [1,6,0,0,10,4,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step191489 : Forces 13 101 12 [1,6,11,0,10,4,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step191490 : Forces 13 101 12 [1,6,0,11,10,4,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step363343 : Forces 13 101 14 [1,6,0,0,10,4,8,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363344 : Forces 13 101 14 [1,6,13,0,10,4,8,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435468 : Forces 13 101 16 [1,6,0,13,10,4,8,9,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435469 : Forces 13 101 16 [1,6,15,13,10,4,8,9,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step435470 : Forces 13 101 16 [1,6,0,13,10,4,8,9,11,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411303 : Forces 13 101 15 [1,6,0,13,10,4,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step435468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363345 : Forces 13 101 14 [1,6,0,13,10,4,8,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411303
  decide +kernel

theorem step363346 : Forces 13 101 14 [1,6,0,0,10,4,8,9,11,13,2,3] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step279401 : Forces 13 101 13 [1,6,0,0,10,4,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363344⟩, step363345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191491 : Forces 13 101 12 [1,6,0,0,10,4,8,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279401
  decide +kernel

theorem step191492 : Forces 13 101 12 [1,6,0,0,10,4,8,9,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step120259 : Forces 13 101 11 [1,6,0,0,10,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191489⟩, step191490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191491⟩, step191492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191493 : Forces 13 101 12 [1,6,0,0,0,4,8,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191494 : Forces 13 101 12 [1,6,11,0,0,4,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step363347 : Forces 13 101 14 [1,6,0,11,0,4,8,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363348 : Forces 13 101 14 [1,6,13,11,0,4,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363349 : Forces 13 101 14 [1,6,0,11,13,4,8,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step363350 : Forces 13 101 14 [1,6,0,11,0,4,8,9,10,13,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step279402 : Forces 13 101 13 [1,6,0,11,0,4,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step363347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363348⟩, True.intro⟩, step363349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191495 : Forces 13 101 12 [1,6,0,11,0,4,8,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279402
  decide +kernel

theorem step363351 : Forces 13 101 14 [1,6,0,0,11,4,8,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363352 : Forces 13 101 14 [1,6,13,0,11,4,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step411304 : Forces 13 101 15 [1,6,0,13,11,4,8,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411305 : Forces 13 101 15 [1,6,14,13,11,4,8,9,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step411306 : Forces 13 101 15 [1,6,0,13,11,4,8,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363353 : Forces 13 101 14 [1,6,0,13,11,4,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step411304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363354 : Forces 13 101 14 [1,6,0,0,11,4,8,9,10,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279403 : Forces 13 101 13 [1,6,0,0,11,4,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step363351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363352⟩, step363353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191496 : Forces 13 101 12 [1,6,0,0,11,4,8,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279403
  decide +kernel

theorem step191497 : Forces 13 101 12 [1,6,0,0,0,4,8,9,10,11,2,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step120260 : Forces 13 101 11 [1,6,0,0,0,4,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191494⟩, step191495⟩, step191496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120261 : Forces 13 101 11 [1,6,0,0,0,4,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65360 : Forces 13 101 10 [1,6,0,0,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120257⟩, step120258⟩, step120259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120260⟩, step120261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120262 : Forces 13 101 11 [1,6,0,0,0,4,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step191498 : Forces 13 101 12 [1,6,10,0,0,4,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363355 : Forces 13 101 14 [1,6,10,11,0,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363356 : Forces 13 101 14 [1,6,10,11,13,4,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step363357 : Forces 13 101 14 [1,6,10,11,0,4,8,13,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step363358 : Forces 13 101 14 [1,6,10,11,0,4,8,0,9,13,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step279404 : Forces 13 101 13 [1,6,10,11,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363356⟩, True.intro⟩, True.intro⟩, step363357⟩, True.intro⟩, step363358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191499 : Forces 13 101 12 [1,6,10,11,0,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279404
  decide +kernel

theorem step363359 : Forces 13 101 14 [1,6,10,0,11,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363360 : Forces 13 101 14 [1,6,10,13,11,4,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411307 : Forces 13 101 15 [1,6,10,0,11,4,8,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411308 : Forces 13 101 15 [1,6,10,14,11,4,8,13,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step411309 : Forces 13 101 15 [1,6,10,0,11,4,8,13,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363361 : Forces 13 101 14 [1,6,10,0,11,4,8,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step411307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363362 : Forces 13 101 14 [1,6,10,0,11,4,8,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279405 : Forces 13 101 13 [1,6,10,0,11,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363361⟩, True.intro⟩, step363362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191500 : Forces 13 101 12 [1,6,10,0,11,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279405
  decide +kernel

theorem step363363 : Forces 13 101 14 [1,6,10,0,0,4,8,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363364 : Forces 13 101 14 [1,6,10,13,0,4,8,11,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step363365 : Forces 13 101 14 [1,6,10,0,13,4,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step363366 : Forces 13 101 14 [1,6,10,0,0,4,8,11,9,13,2,3] [] Required := by
  refine priced 2 [(2,p 0x162108)] ?_
  decide +kernel

theorem step279406 : Forces 13 101 13 [1,6,10,0,0,4,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363364⟩, step363365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191501 : Forces 13 101 12 [1,6,10,0,0,4,8,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279406
  decide +kernel

theorem step191502 : Forces 13 101 12 [1,6,10,0,0,4,8,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120263 : Forces 13 101 11 [1,6,10,0,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191499⟩, step191500⟩, True.intro⟩, True.intro⟩, step191501⟩, True.intro⟩, step191502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191503 : Forces 13 101 12 [1,6,0,10,0,4,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363367 : Forces 13 101 14 [1,6,11,10,0,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363368 : Forces 13 101 14 [1,6,11,10,13,4,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step363369 : Forces 13 101 14 [1,6,11,10,0,4,8,13,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step363370 : Forces 13 101 14 [1,6,11,10,0,4,8,0,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279407 : Forces 13 101 13 [1,6,11,10,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363368⟩, True.intro⟩, True.intro⟩, step363369⟩, True.intro⟩, step363370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191504 : Forces 13 101 12 [1,6,11,10,0,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279407
  decide +kernel

theorem step363371 : Forces 13 101 14 [1,6,0,10,11,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363372 : Forces 13 101 14 [1,6,13,10,11,4,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363373 : Forces 13 101 14 [1,6,0,10,11,4,8,13,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step363374 : Forces 13 101 14 [1,6,0,10,11,4,8,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279408 : Forces 13 101 13 [1,6,0,10,11,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363373⟩, True.intro⟩, step363374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191505 : Forces 13 101 12 [1,6,0,10,11,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279408
  decide +kernel

theorem step363375 : Forces 13 101 14 [1,6,0,10,0,4,8,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363376 : Forces 13 101 14 [1,6,13,10,0,4,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363377 : Forces 13 101 14 [1,6,0,10,13,4,8,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363378 : Forces 13 101 14 [1,6,0,10,0,4,8,11,9,13,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step279409 : Forces 13 101 13 [1,6,0,10,0,4,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363376⟩, True.intro⟩, step363377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191506 : Forces 13 101 12 [1,6,0,10,0,4,8,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279409
  decide +kernel

theorem step411310 : Forces 13 101 15 [1,6,0,10,0,4,8,0,9,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411311 : Forces 13 101 15 [1,6,14,10,0,4,8,0,9,11,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step411312 : Forces 13 101 15 [1,6,0,10,14,4,8,0,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c24318818c2)] ?_
  decide +kernel

theorem step411313 : Forces 13 101 15 [1,6,0,10,0,4,8,14,9,11,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step363379 : Forces 13 101 14 [1,6,0,10,0,4,8,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step411310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411311⟩, True.intro⟩, step411312⟩, True.intro⟩, True.intro⟩, step411313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279410 : Forces 13 101 13 [1,6,0,10,0,4,8,0,9,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363379
  decide +kernel

theorem step191507 : Forces 13 101 12 [1,6,0,10,0,4,8,0,9,11,2,3] [] Required := by
  refine advance 5 7 ?_ step279410
  decide +kernel

theorem step120264 : Forces 13 101 11 [1,6,0,10,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191504⟩, True.intro⟩, step191505⟩, True.intro⟩, True.intro⟩, step191506⟩, True.intro⟩, step191507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191508 : Forces 13 101 12 [1,6,0,0,10,4,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363380 : Forces 13 101 14 [1,6,11,0,10,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435471 : Forces 13 101 16 [1,6,11,13,10,4,8,0,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435472 : Forces 13 101 16 [1,6,11,13,10,4,8,15,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435473 : Forces 13 101 16 [1,6,11,13,10,4,8,0,9,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411314 : Forces 13 101 15 [1,6,11,13,10,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step435471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435472⟩, True.intro⟩, step435473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363381 : Forces 13 101 14 [1,6,11,13,10,4,8,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411314
  decide +kernel

theorem step363382 : Forces 13 101 14 [1,6,11,0,10,4,8,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363383 : Forces 13 101 14 [1,6,11,0,10,4,8,0,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279411 : Forces 13 101 13 [1,6,11,0,10,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363382⟩, True.intro⟩, step363383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191509 : Forces 13 101 12 [1,6,11,0,10,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279411
  decide +kernel

theorem step363384 : Forces 13 101 14 [1,6,0,11,10,4,8,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step435474 : Forces 13 101 16 [1,6,13,11,10,4,8,0,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435475 : Forces 13 101 16 [1,6,13,11,10,4,8,15,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435476 : Forces 13 101 16 [1,6,13,11,10,4,8,0,9,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step411315 : Forces 13 101 15 [1,6,13,11,10,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step435474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435475⟩, True.intro⟩, step435476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363385 : Forces 13 101 14 [1,6,13,11,10,4,8,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411315
  decide +kernel

theorem step363386 : Forces 13 101 14 [1,6,0,11,10,4,8,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363387 : Forces 13 101 14 [1,6,0,11,10,4,8,0,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step279412 : Forces 13 101 13 [1,6,0,11,10,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363386⟩, True.intro⟩, step363387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191510 : Forces 13 101 12 [1,6,0,11,10,4,8,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279412
  decide +kernel

theorem step363388 : Forces 13 101 14 [1,6,0,0,10,4,8,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363389 : Forces 13 101 14 [1,6,13,0,10,4,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363390 : Forces 13 101 14 [1,6,0,13,10,4,8,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363391 : Forces 13 101 14 [1,6,0,0,10,4,8,11,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step279413 : Forces 13 101 13 [1,6,0,0,10,4,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363389⟩, step363390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191511 : Forces 13 101 12 [1,6,0,0,10,4,8,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279413
  decide +kernel

theorem step191512 : Forces 13 101 12 [1,6,0,0,10,4,8,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step120265 : Forces 13 101 11 [1,6,0,0,10,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191509⟩, step191510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191511⟩, True.intro⟩, step191512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191513 : Forces 13 101 12 [1,6,0,0,0,4,8,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191514 : Forces 13 101 12 [1,6,11,0,0,4,8,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step363392 : Forces 13 101 14 [1,6,0,11,0,4,8,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363393 : Forces 13 101 14 [1,6,13,11,0,4,8,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step411316 : Forces 13 101 15 [1,6,0,11,13,4,8,10,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411317 : Forces 13 101 15 [1,6,14,11,13,4,8,10,9,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step411318 : Forces 13 101 15 [1,6,0,11,13,4,8,10,9,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363394 : Forces 13 101 14 [1,6,0,11,13,4,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step411316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363395 : Forces 13 101 14 [1,6,0,11,0,4,8,10,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279414 : Forces 13 101 13 [1,6,0,11,0,4,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363393⟩, True.intro⟩, step363394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191515 : Forces 13 101 12 [1,6,0,11,0,4,8,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279414
  decide +kernel

theorem step363396 : Forces 13 101 14 [1,6,0,0,11,4,8,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363397 : Forces 13 101 14 [1,6,13,0,11,4,8,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step411319 : Forces 13 101 15 [1,6,0,13,11,4,8,10,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411320 : Forces 13 101 15 [1,6,14,13,11,4,8,10,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step411321 : Forces 13 101 15 [1,6,0,13,11,4,8,10,9,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363398 : Forces 13 101 14 [1,6,0,13,11,4,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step411319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363399 : Forces 13 101 14 [1,6,0,0,11,4,8,10,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279415 : Forces 13 101 13 [1,6,0,0,11,4,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363397⟩, step363398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191516 : Forces 13 101 12 [1,6,0,0,11,4,8,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279415
  decide +kernel

theorem step191517 : Forces 13 101 12 [1,6,0,0,0,4,8,10,9,11,2,3] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step120266 : Forces 13 101 11 [1,6,0,0,0,4,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191514⟩, step191515⟩, step191516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120267 : Forces 13 101 11 [1,6,0,0,0,4,8,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65361 : Forces 13 101 10 [1,6,0,0,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120263⟩, step120264⟩, step120265⟩, True.intro⟩, True.intro⟩, step120266⟩, True.intro⟩, step120267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65362 : Forces 13 101 10 [1,6,0,0,0,4,8,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step30871 : Forces 13 101 9 [1,6,0,0,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65357⟩, step65358⟩, step65359⟩, True.intro⟩, True.intro⟩, step65360⟩, step65361⟩, step65362⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
