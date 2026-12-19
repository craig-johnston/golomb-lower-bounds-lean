import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24671 : Forces 13 101 9 [1,2,0,7,0,0,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step24672 : Forces 13 101 9 [1,2,8,7,0,0,0,0,6,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step106869 : Forces 13 101 11 [1,2,0,7,8,0,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106870 : Forces 13 101 11 [1,2,10,7,8,0,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step173274 : Forces 13 101 12 [1,2,0,7,8,10,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173275 : Forces 13 101 12 [1,2,11,7,8,10,0,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step261326 : Forces 13 101 13 [1,2,0,7,8,10,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261327 : Forces 13 101 13 [1,2,12,7,8,10,11,0,6,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step261328 : Forces 13 101 13 [1,2,0,7,8,10,11,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261329 : Forces 13 101 13 [1,2,0,7,8,10,11,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173276 : Forces 13 101 12 [1,2,0,7,8,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261328⟩, True.intro⟩, step261329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261330 : Forces 13 101 13 [1,2,0,7,8,10,0,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261331 : Forces 13 101 13 [1,2,12,7,8,10,0,11,6,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step352508 : Forces 13 101 14 [1,2,0,7,8,10,12,11,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352509 : Forces 13 101 14 [1,2,13,7,8,10,12,11,6,0,5,4] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step352510 : Forces 13 101 14 [1,2,0,7,8,10,12,11,6,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step261332 : Forces 13 101 13 [1,2,0,7,8,10,12,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step352508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261333 : Forces 13 101 13 [1,2,0,7,8,10,0,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173277 : Forces 13 101 12 [1,2,0,7,8,10,0,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261332⟩, True.intro⟩, True.intro⟩, step261333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261334 : Forces 13 101 13 [1,2,0,7,8,10,0,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step261335 : Forces 13 101 13 [1,2,12,7,8,10,0,0,6,11,5,4] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step261336 : Forces 13 101 13 [1,2,0,7,8,10,12,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step261337 : Forces 13 101 13 [1,2,0,7,8,10,0,12,6,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step173278 : Forces 13 101 12 [1,2,0,7,8,10,0,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261336⟩, step261337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106871 : Forces 13 101 11 [1,2,0,7,8,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173276⟩, step173277⟩, True.intro⟩, step173278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173279 : Forces 13 101 12 [1,2,0,7,8,0,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173280 : Forces 13 101 12 [1,2,11,7,8,0,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step261338 : Forces 13 101 13 [1,2,0,7,8,11,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261339 : Forces 13 101 13 [1,2,12,7,8,11,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step352511 : Forces 13 101 14 [1,2,0,7,8,11,10,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352512 : Forces 13 101 14 [1,2,13,7,8,11,10,12,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step352513 : Forces 13 101 14 [1,2,0,7,8,11,10,12,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261340 : Forces 13 101 13 [1,2,0,7,8,11,10,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261341 : Forces 13 101 13 [1,2,0,7,8,11,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173281 : Forces 13 101 12 [1,2,0,7,8,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261340⟩, True.intro⟩, step261341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261342 : Forces 13 101 13 [1,2,0,7,8,0,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261343 : Forces 13 101 13 [1,2,12,7,8,0,10,11,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step261344 : Forces 13 101 13 [1,2,0,7,8,12,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261345 : Forces 13 101 13 [1,2,0,7,8,0,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173282 : Forces 13 101 12 [1,2,0,7,8,0,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261343⟩, True.intro⟩, True.intro⟩, step261344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261346 : Forces 13 101 13 [1,2,0,7,8,0,10,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261347 : Forces 13 101 13 [1,2,12,7,8,0,10,0,6,11,5,4] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step261348 : Forces 13 101 13 [1,2,0,7,8,12,10,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261349 : Forces 13 101 13 [1,2,0,7,8,0,10,12,6,11,5,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step173283 : Forces 13 101 12 [1,2,0,7,8,0,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261347⟩, True.intro⟩, True.intro⟩, step261348⟩, True.intro⟩, step261349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106872 : Forces 13 101 11 [1,2,0,7,8,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173280⟩, True.intro⟩, True.intro⟩, step173281⟩, True.intro⟩, step173282⟩, True.intro⟩, step173283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173284 : Forces 13 101 12 [1,2,0,7,8,0,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173285 : Forces 13 101 12 [1,2,11,7,8,0,0,10,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step261350 : Forces 13 101 13 [1,2,0,7,8,11,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261351 : Forces 13 101 13 [1,2,12,7,8,11,0,10,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step352514 : Forces 13 101 14 [1,2,0,7,8,11,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352515 : Forces 13 101 14 [1,2,13,7,8,11,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352516 : Forces 13 101 14 [1,2,0,7,8,11,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261352 : Forces 13 101 13 [1,2,0,7,8,11,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352517 : Forces 13 101 14 [1,2,0,7,8,11,0,10,6,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352518 : Forces 13 101 14 [1,2,13,7,8,11,0,10,6,12,5,4] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step352519 : Forces 13 101 14 [1,2,0,7,8,11,13,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step261353 : Forces 13 101 13 [1,2,0,7,8,11,0,10,6,12,5,4] [] Required := by
  refine splitGap ?_ step352517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173286 : Forces 13 101 12 [1,2,0,7,8,11,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261352⟩, True.intro⟩, True.intro⟩, step261353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261354 : Forces 13 101 13 [1,2,0,7,8,0,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261355 : Forces 13 101 13 [1,2,12,7,8,0,11,10,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step261356 : Forces 13 101 13 [1,2,0,7,8,12,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261357 : Forces 13 101 13 [1,2,0,7,8,0,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173287 : Forces 13 101 12 [1,2,0,7,8,0,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261355⟩, True.intro⟩, True.intro⟩, step261356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173288 : Forces 13 101 12 [1,2,0,7,8,0,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106873 : Forces 13 101 11 [1,2,0,7,8,0,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173285⟩, True.intro⟩, True.intro⟩, step173286⟩, step173287⟩, True.intro⟩, True.intro⟩, step173288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106874 : Forces 13 101 11 [1,2,0,7,8,0,0,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55062 : Forces 13 101 10 [1,2,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106870⟩, True.intro⟩, True.intro⟩, step106871⟩, step106872⟩, step106873⟩, True.intro⟩, step106874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24673 : Forces 13 101 9 [1,2,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55062
  decide +kernel

theorem step106875 : Forces 13 101 11 [1,2,0,7,0,8,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106876 : Forces 13 101 11 [1,2,10,7,0,8,0,0,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step173289 : Forces 13 101 12 [1,2,0,7,10,8,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173290 : Forces 13 101 12 [1,2,11,7,10,8,0,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step261358 : Forces 13 101 13 [1,2,0,7,10,8,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261359 : Forces 13 101 13 [1,2,12,7,10,8,11,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step261360 : Forces 13 101 13 [1,2,0,7,10,8,11,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261361 : Forces 13 101 13 [1,2,0,7,10,8,11,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173291 : Forces 13 101 12 [1,2,0,7,10,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261360⟩, True.intro⟩, step261361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173292 : Forces 13 101 12 [1,2,0,7,10,8,0,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step173293 : Forces 13 101 12 [1,2,0,7,10,8,0,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106877 : Forces 13 101 11 [1,2,0,7,10,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173291⟩, step173292⟩, True.intro⟩, step173293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173294 : Forces 13 101 12 [1,2,0,7,0,8,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173295 : Forces 13 101 12 [1,2,11,7,0,8,10,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step173296 : Forces 13 101 12 [1,2,0,7,11,8,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261362 : Forces 13 101 13 [1,2,0,7,0,8,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261363 : Forces 13 101 13 [1,2,12,7,0,8,10,11,6,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step261364 : Forces 13 101 13 [1,2,0,7,12,8,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261365 : Forces 13 101 13 [1,2,0,7,0,8,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173297 : Forces 13 101 12 [1,2,0,7,0,8,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261363⟩, True.intro⟩, step261364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261366 : Forces 13 101 13 [1,2,0,7,0,8,10,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step261367 : Forces 13 101 13 [1,2,12,7,0,8,10,0,6,11,5,4] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step261368 : Forces 13 101 13 [1,2,0,7,12,8,10,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261369 : Forces 13 101 13 [1,2,0,7,0,8,10,12,6,11,5,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step173298 : Forces 13 101 12 [1,2,0,7,0,8,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261367⟩, True.intro⟩, step261368⟩, True.intro⟩, True.intro⟩, step261369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106878 : Forces 13 101 11 [1,2,0,7,0,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173295⟩, True.intro⟩, step173296⟩, True.intro⟩, True.intro⟩, step173297⟩, True.intro⟩, step173298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173299 : Forces 13 101 12 [1,2,0,7,0,8,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173300 : Forces 13 101 12 [1,2,11,7,0,8,0,10,6,0,5,4] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step261370 : Forces 13 101 13 [1,2,0,7,11,8,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261371 : Forces 13 101 13 [1,2,12,7,11,8,0,10,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step352520 : Forces 13 101 14 [1,2,0,7,11,8,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352521 : Forces 13 101 14 [1,2,13,7,11,8,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352522 : Forces 13 101 14 [1,2,0,7,11,8,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261372 : Forces 13 101 13 [1,2,0,7,11,8,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261373 : Forces 13 101 13 [1,2,0,7,11,8,0,10,6,12,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173301 : Forces 13 101 12 [1,2,0,7,11,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261372⟩, True.intro⟩, True.intro⟩, step261373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261374 : Forces 13 101 13 [1,2,0,7,0,8,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261375 : Forces 13 101 13 [1,2,12,7,0,8,11,10,6,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step261376 : Forces 13 101 13 [1,2,0,7,12,8,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261377 : Forces 13 101 13 [1,2,0,7,0,8,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173302 : Forces 13 101 12 [1,2,0,7,0,8,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261375⟩, True.intro⟩, step261376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173303 : Forces 13 101 12 [1,2,0,7,0,8,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106879 : Forces 13 101 11 [1,2,0,7,0,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173300⟩, True.intro⟩, step173301⟩, True.intro⟩, step173302⟩, True.intro⟩, True.intro⟩, step173303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173304 : Forces 13 101 12 [1,2,0,7,0,8,0,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173305 : Forces 13 101 12 [1,2,11,7,0,8,0,0,6,10,5,4] [] Required := by
  refine collision 0 4 8 11 21 ?_
  decide +kernel

theorem step173306 : Forces 13 101 12 [1,2,0,7,11,8,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step173307 : Forces 13 101 12 [1,2,0,7,0,8,11,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173308 : Forces 13 101 12 [1,2,0,7,0,8,0,11,6,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106880 : Forces 13 101 11 [1,2,0,7,0,8,0,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173305⟩, True.intro⟩, step173306⟩, True.intro⟩, step173307⟩, step173308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55063 : Forces 13 101 10 [1,2,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106876⟩, True.intro⟩, step106877⟩, True.intro⟩, step106878⟩, step106879⟩, True.intro⟩, step106880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24674 : Forces 13 101 9 [1,2,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55063
  decide +kernel

theorem step106881 : Forces 13 101 11 [1,2,0,7,0,0,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106882 : Forces 13 101 11 [1,2,10,7,0,0,8,0,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step173309 : Forces 13 101 12 [1,2,0,7,10,0,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173310 : Forces 13 101 12 [1,2,11,7,10,0,8,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step261378 : Forces 13 101 13 [1,2,0,7,10,11,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261379 : Forces 13 101 13 [1,2,12,7,10,11,8,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step352523 : Forces 13 101 14 [1,2,0,7,10,11,8,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352524 : Forces 13 101 14 [1,2,13,7,10,11,8,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step352525 : Forces 13 101 14 [1,2,0,7,10,11,8,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step261380 : Forces 13 101 13 [1,2,0,7,10,11,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261381 : Forces 13 101 13 [1,2,0,7,10,11,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173311 : Forces 13 101 12 [1,2,0,7,10,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261380⟩, True.intro⟩, step261381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173312 : Forces 13 101 12 [1,2,0,7,10,0,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step173313 : Forces 13 101 12 [1,2,0,7,10,0,8,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106883 : Forces 13 101 11 [1,2,0,7,10,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173310⟩, True.intro⟩, True.intro⟩, step173311⟩, True.intro⟩, step173312⟩, True.intro⟩, step173313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173314 : Forces 13 101 12 [1,2,0,7,0,10,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173315 : Forces 13 101 12 [1,2,11,7,0,10,8,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step173316 : Forces 13 101 12 [1,2,0,7,11,10,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261382 : Forces 13 101 13 [1,2,0,7,0,10,8,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261383 : Forces 13 101 13 [1,2,12,7,0,10,8,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step261384 : Forces 13 101 13 [1,2,0,7,12,10,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261385 : Forces 13 101 13 [1,2,0,7,0,10,8,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173317 : Forces 13 101 12 [1,2,0,7,0,10,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261383⟩, True.intro⟩, step261384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261386 : Forces 13 101 13 [1,2,0,7,0,10,8,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step261387 : Forces 13 101 13 [1,2,12,7,0,10,8,0,6,11,5,4] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step261388 : Forces 13 101 13 [1,2,0,7,12,10,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step261389 : Forces 13 101 13 [1,2,0,7,0,10,8,12,6,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step173318 : Forces 13 101 12 [1,2,0,7,0,10,8,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261387⟩, True.intro⟩, step261388⟩, True.intro⟩, True.intro⟩, step261389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106884 : Forces 13 101 11 [1,2,0,7,0,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173315⟩, True.intro⟩, step173316⟩, True.intro⟩, True.intro⟩, step173317⟩, True.intro⟩, step173318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173319 : Forces 13 101 12 [1,2,0,7,0,0,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173320 : Forces 13 101 12 [1,2,11,7,0,0,8,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step173321 : Forces 13 101 12 [1,2,0,7,11,0,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261390 : Forces 13 101 13 [1,2,0,7,0,11,8,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261391 : Forces 13 101 13 [1,2,12,7,0,11,8,10,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step261392 : Forces 13 101 13 [1,2,0,7,12,11,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step261393 : Forces 13 101 13 [1,2,0,7,0,11,8,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173322 : Forces 13 101 12 [1,2,0,7,0,11,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261391⟩, True.intro⟩, step261392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173323 : Forces 13 101 12 [1,2,0,7,0,0,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106885 : Forces 13 101 11 [1,2,0,7,0,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173320⟩, True.intro⟩, step173321⟩, step173322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173324 : Forces 13 101 12 [1,2,0,7,0,0,8,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step173325 : Forces 13 101 12 [1,2,11,7,0,0,8,0,6,10,5,4] [] Required := by
  refine collision 0 4 8 11 21 ?_
  decide +kernel

theorem step261394 : Forces 13 101 13 [1,2,0,7,11,0,8,0,6,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261395 : Forces 13 101 13 [1,2,12,7,11,0,8,0,6,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step352526 : Forces 13 101 14 [1,2,0,7,11,12,8,0,6,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352527 : Forces 13 101 14 [1,2,13,7,11,12,8,0,6,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352528 : Forces 13 101 14 [1,2,0,7,11,12,8,13,6,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step261396 : Forces 13 101 13 [1,2,0,7,11,12,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step352526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261397 : Forces 13 101 13 [1,2,0,7,11,0,8,12,6,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173326 : Forces 13 101 12 [1,2,0,7,11,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step261394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261395⟩, True.intro⟩, True.intro⟩, step261396⟩, True.intro⟩, step261397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173327 : Forces 13 101 12 [1,2,0,7,0,11,8,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173328 : Forces 13 101 12 [1,2,0,7,0,0,8,11,6,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step106886 : Forces 13 101 11 [1,2,0,7,0,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173325⟩, True.intro⟩, step173326⟩, step173327⟩, True.intro⟩, step173328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55064 : Forces 13 101 10 [1,2,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106882⟩, True.intro⟩, step106883⟩, step106884⟩, True.intro⟩, step106885⟩, True.intro⟩, step106886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24675 : Forces 13 101 9 [1,2,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55064
  decide +kernel

theorem step106887 : Forces 13 101 11 [1,2,0,7,0,0,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106888 : Forces 13 101 11 [1,2,10,7,0,0,0,8,6,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step173329 : Forces 13 101 12 [1,2,0,7,10,0,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173330 : Forces 13 101 12 [1,2,11,7,10,0,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261398 : Forces 13 101 13 [1,2,0,7,10,11,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261399 : Forces 13 101 13 [1,2,12,7,10,11,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352529 : Forces 13 101 14 [1,2,0,7,10,11,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352530 : Forces 13 101 14 [1,2,13,7,10,11,12,8,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step352531 : Forces 13 101 14 [1,2,0,7,10,11,12,8,6,13,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step261400 : Forces 13 101 13 [1,2,0,7,10,11,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261401 : Forces 13 101 13 [1,2,0,7,10,11,0,8,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173331 : Forces 13 101 12 [1,2,0,7,10,11,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261400⟩, True.intro⟩, True.intro⟩, step261401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261402 : Forces 13 101 13 [1,2,0,7,10,0,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261403 : Forces 13 101 13 [1,2,12,7,10,0,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352532 : Forces 13 101 14 [1,2,0,7,10,12,11,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352533 : Forces 13 101 14 [1,2,13,7,10,12,11,8,6,0,5,4] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step352534 : Forces 13 101 14 [1,2,0,7,10,12,11,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step261404 : Forces 13 101 13 [1,2,0,7,10,12,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261405 : Forces 13 101 13 [1,2,0,7,10,0,11,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173332 : Forces 13 101 12 [1,2,0,7,10,0,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261403⟩, True.intro⟩, True.intro⟩, step261404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173333 : Forces 13 101 12 [1,2,0,7,10,0,0,8,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106889 : Forces 13 101 11 [1,2,0,7,10,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173330⟩, True.intro⟩, True.intro⟩, step173331⟩, step173332⟩, True.intro⟩, True.intro⟩, step173333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173334 : Forces 13 101 12 [1,2,0,7,0,10,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173335 : Forces 13 101 12 [1,2,11,7,0,10,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261406 : Forces 13 101 13 [1,2,0,7,11,10,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261407 : Forces 13 101 13 [1,2,12,7,11,10,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352535 : Forces 13 101 14 [1,2,0,7,11,10,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352536 : Forces 13 101 14 [1,2,13,7,11,10,12,8,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step352537 : Forces 13 101 14 [1,2,0,7,11,10,12,8,6,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step261408 : Forces 13 101 13 [1,2,0,7,11,10,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261409 : Forces 13 101 13 [1,2,0,7,11,10,0,8,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173336 : Forces 13 101 12 [1,2,0,7,11,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261408⟩, True.intro⟩, True.intro⟩, step261409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261410 : Forces 13 101 13 [1,2,0,7,0,10,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261411 : Forces 13 101 13 [1,2,12,7,0,10,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261412 : Forces 13 101 13 [1,2,0,7,12,10,11,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261413 : Forces 13 101 13 [1,2,0,7,0,10,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173337 : Forces 13 101 12 [1,2,0,7,0,10,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261411⟩, True.intro⟩, step261412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173338 : Forces 13 101 12 [1,2,0,7,0,10,0,8,6,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106890 : Forces 13 101 11 [1,2,0,7,0,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173335⟩, True.intro⟩, step173336⟩, True.intro⟩, step173337⟩, True.intro⟩, True.intro⟩, step173338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173339 : Forces 13 101 12 [1,2,0,7,0,0,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173340 : Forces 13 101 12 [1,2,11,7,0,0,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173341 : Forces 13 101 12 [1,2,0,7,11,0,10,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261414 : Forces 13 101 13 [1,2,0,7,0,11,10,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261415 : Forces 13 101 13 [1,2,12,7,0,11,10,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352538 : Forces 13 101 14 [1,2,0,7,12,11,10,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352539 : Forces 13 101 14 [1,2,13,7,12,11,10,8,6,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352540 : Forces 13 101 14 [1,2,0,7,12,11,10,8,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step261416 : Forces 13 101 13 [1,2,0,7,12,11,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261417 : Forces 13 101 13 [1,2,0,7,0,11,10,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173342 : Forces 13 101 12 [1,2,0,7,0,11,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261415⟩, True.intro⟩, step261416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173343 : Forces 13 101 12 [1,2,0,7,0,0,10,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106891 : Forces 13 101 11 [1,2,0,7,0,0,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173340⟩, True.intro⟩, step173341⟩, step173342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106892 : Forces 13 101 11 [1,2,0,7,0,0,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step55065 : Forces 13 101 10 [1,2,0,7,0,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step106887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106888⟩, True.intro⟩, step106889⟩, step106890⟩, step106891⟩, True.intro⟩, True.intro⟩, step106892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24676 : Forces 13 101 9 [1,2,0,7,0,0,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55065
  decide +kernel

theorem step24677 : Forces 13 101 9 [1,2,0,7,0,0,0,0,6,8,5,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step11079 : Forces 13 101 8 [1,2,0,7,0,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step24671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24672⟩, True.intro⟩, step24673⟩, step24674⟩, step24675⟩, step24676⟩, True.intro⟩, step24677⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
