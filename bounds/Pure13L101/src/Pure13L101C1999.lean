import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96885 : Forces 13 101 10 [3,1,0,6,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step96886 : Forces 13 101 10 [3,1,9,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step162012 : Forces 13 101 11 [3,1,0,6,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step162013 : Forces 13 101 11 [3,1,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step247201 : Forces 13 101 12 [3,1,0,6,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247202 : Forces 13 101 12 [3,1,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343481 : Forces 13 101 13 [3,1,0,6,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343482 : Forces 13 101 13 [3,1,12,6,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step401236 : Forces 13 101 14 [3,1,0,6,9,10,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401237 : Forces 13 101 14 [3,1,13,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step401238 : Forces 13 101 14 [3,1,0,6,9,10,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343483 : Forces 13 101 13 [3,1,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343484 : Forces 13 101 13 [3,1,0,6,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step247203 : Forces 13 101 12 [3,1,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343483⟩, True.intro⟩, step343484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247204 : Forces 13 101 12 [3,1,0,6,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step247205 : Forces 13 101 12 [3,1,0,6,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162014 : Forces 13 101 11 [3,1,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247203⟩, step247204⟩, True.intro⟩, step247205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247206 : Forces 13 101 12 [3,1,0,6,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247207 : Forces 13 101 12 [3,1,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343485 : Forces 13 101 13 [3,1,0,6,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343486 : Forces 13 101 13 [3,1,12,6,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step343487 : Forces 13 101 13 [3,1,0,6,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343488 : Forces 13 101 13 [3,1,0,6,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step247208 : Forces 13 101 12 [3,1,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343487⟩, True.intro⟩, step343488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343489 : Forces 13 101 13 [3,1,0,6,9,0,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343490 : Forces 13 101 13 [3,1,12,6,9,0,10,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step343491 : Forces 13 101 13 [3,1,0,6,9,12,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343492 : Forces 13 101 13 [3,1,0,6,9,0,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247209 : Forces 13 101 12 [3,1,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step343489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343490⟩, True.intro⟩, True.intro⟩, step343491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343493 : Forces 13 101 13 [3,1,0,6,9,0,10,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343494 : Forces 13 101 13 [3,1,12,6,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401239 : Forces 13 101 14 [3,1,0,6,9,12,10,0,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401240 : Forces 13 101 14 [3,1,13,6,9,12,10,0,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step401241 : Forces 13 101 14 [3,1,0,6,9,12,10,13,8,11,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step343495 : Forces 13 101 13 [3,1,0,6,9,12,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step401239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401242 : Forces 13 101 14 [3,1,0,6,9,0,10,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401243 : Forces 13 101 14 [3,1,13,6,9,0,10,12,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step401244 : Forces 13 101 14 [3,1,0,6,9,13,10,12,8,11,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step343496 : Forces 13 101 13 [3,1,0,6,9,0,10,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step401242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401243⟩, True.intro⟩, True.intro⟩, step401244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247210 : Forces 13 101 12 [3,1,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step343493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343494⟩, True.intro⟩, True.intro⟩, step343495⟩, True.intro⟩, step343496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162015 : Forces 13 101 11 [3,1,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247207⟩, True.intro⟩, True.intro⟩, step247208⟩, True.intro⟩, step247209⟩, True.intro⟩, step247210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247211 : Forces 13 101 12 [3,1,0,6,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247212 : Forces 13 101 12 [3,1,11,6,9,0,0,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step343497 : Forces 13 101 13 [3,1,0,6,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343498 : Forces 13 101 13 [3,1,12,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step401245 : Forces 13 101 14 [3,1,0,6,9,11,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401246 : Forces 13 101 14 [3,1,13,6,9,11,12,10,8,0,5,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step401247 : Forces 13 101 14 [3,1,0,6,9,11,12,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step343499 : Forces 13 101 13 [3,1,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343500 : Forces 13 101 13 [3,1,0,6,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step247213 : Forces 13 101 12 [3,1,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343499⟩, True.intro⟩, True.intro⟩, step343500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343501 : Forces 13 101 13 [3,1,0,6,9,0,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343502 : Forces 13 101 13 [3,1,12,6,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343503 : Forces 13 101 13 [3,1,0,6,9,12,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step401248 : Forces 13 101 14 [3,1,0,6,9,0,11,10,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401249 : Forces 13 101 14 [3,1,13,6,9,0,11,10,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step430981 : Forces 13 101 15 [3,1,0,6,9,13,11,10,8,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step430982 : Forces 13 101 15 [3,1,14,6,9,13,11,10,8,12,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step401250 : Forces 13 101 14 [3,1,0,6,9,13,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step430981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343504 : Forces 13 101 13 [3,1,0,6,9,0,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step401248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401249⟩, True.intro⟩, True.intro⟩, step401250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247214 : Forces 13 101 12 [3,1,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343502⟩, True.intro⟩, True.intro⟩, step343503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247215 : Forces 13 101 12 [3,1,0,6,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162016 : Forces 13 101 11 [3,1,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247212⟩, True.intro⟩, True.intro⟩, step247213⟩, step247214⟩, True.intro⟩, True.intro⟩, step247215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162017 : Forces 13 101 11 [3,1,0,6,9,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96887 : Forces 13 101 10 [3,1,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162013⟩, True.intro⟩, True.intro⟩, step162014⟩, step162015⟩, step162016⟩, True.intro⟩, step162017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162018 : Forces 13 101 11 [3,1,0,6,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162019 : Forces 13 101 11 [3,1,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step247216 : Forces 13 101 12 [3,1,0,6,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247217 : Forces 13 101 12 [3,1,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step343505 : Forces 13 101 13 [3,1,0,6,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343506 : Forces 13 101 13 [3,1,12,6,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step343507 : Forces 13 101 13 [3,1,0,6,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343508 : Forces 13 101 13 [3,1,0,6,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step247218 : Forces 13 101 12 [3,1,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343507⟩, True.intro⟩, step343508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247219 : Forces 13 101 12 [3,1,0,6,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step247220 : Forces 13 101 12 [3,1,0,6,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162020 : Forces 13 101 11 [3,1,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247218⟩, step247219⟩, True.intro⟩, step247220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247221 : Forces 13 101 12 [3,1,0,6,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247222 : Forces 13 101 12 [3,1,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step343509 : Forces 13 101 13 [3,1,0,6,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343510 : Forces 13 101 13 [3,1,12,6,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343511 : Forces 13 101 13 [3,1,0,6,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343512 : Forces 13 101 13 [3,1,0,6,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247223 : Forces 13 101 12 [3,1,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343511⟩, True.intro⟩, step343512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247224 : Forces 13 101 12 [3,1,0,6,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247225 : Forces 13 101 12 [3,1,0,6,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162021 : Forces 13 101 11 [3,1,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247222⟩, True.intro⟩, step247223⟩, True.intro⟩, True.intro⟩, step247224⟩, True.intro⟩, step247225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247226 : Forces 13 101 12 [3,1,0,6,0,9,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247227 : Forces 13 101 12 [3,1,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step343513 : Forces 13 101 13 [3,1,0,6,11,9,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343514 : Forces 13 101 13 [3,1,12,6,11,9,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step401251 : Forces 13 101 14 [3,1,0,6,11,9,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401252 : Forces 13 101 14 [3,1,13,6,11,9,12,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step401253 : Forces 13 101 14 [3,1,0,6,11,9,12,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step343515 : Forces 13 101 13 [3,1,0,6,11,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343516 : Forces 13 101 13 [3,1,0,6,11,9,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247228 : Forces 13 101 12 [3,1,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343515⟩, True.intro⟩, True.intro⟩, step343516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343517 : Forces 13 101 13 [3,1,0,6,0,9,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343518 : Forces 13 101 13 [3,1,12,6,0,9,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343519 : Forces 13 101 13 [3,1,0,6,12,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step343520 : Forces 13 101 13 [3,1,0,6,0,9,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247229 : Forces 13 101 12 [3,1,0,6,0,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343518⟩, True.intro⟩, step343519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247230 : Forces 13 101 12 [3,1,0,6,0,9,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162022 : Forces 13 101 11 [3,1,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247227⟩, True.intro⟩, step247228⟩, True.intro⟩, step247229⟩, True.intro⟩, True.intro⟩, step247230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247231 : Forces 13 101 12 [3,1,0,6,0,9,0,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247232 : Forces 13 101 12 [3,1,11,6,0,9,0,0,8,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247233 : Forces 13 101 12 [3,1,0,6,11,9,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step343521 : Forces 13 101 13 [3,1,0,6,0,9,11,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343522 : Forces 13 101 13 [3,1,12,6,0,9,11,0,8,10,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step343523 : Forces 13 101 13 [3,1,0,6,12,9,11,0,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step343524 : Forces 13 101 13 [3,1,0,6,0,9,11,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step247234 : Forces 13 101 12 [3,1,0,6,0,9,11,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step343521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343522⟩, True.intro⟩, step343523⟩, True.intro⟩, True.intro⟩, step343524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343525 : Forces 13 101 13 [3,1,0,6,0,9,0,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343526 : Forces 13 101 13 [3,1,12,6,0,9,0,11,8,10,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step343527 : Forces 13 101 13 [3,1,0,6,12,9,0,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step343528 : Forces 13 101 13 [3,1,0,6,0,9,12,11,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step247235 : Forces 13 101 12 [3,1,0,6,0,9,0,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step343525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343526⟩, True.intro⟩, step343527⟩, True.intro⟩, step343528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162023 : Forces 13 101 11 [3,1,0,6,0,9,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step247231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247232⟩, True.intro⟩, step247233⟩, True.intro⟩, step247234⟩, step247235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96888 : Forces 13 101 10 [3,1,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162019⟩, True.intro⟩, step162020⟩, True.intro⟩, step162021⟩, step162022⟩, True.intro⟩, step162023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162024 : Forces 13 101 11 [3,1,0,6,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162025 : Forces 13 101 11 [3,1,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step247236 : Forces 13 101 12 [3,1,0,6,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247237 : Forces 13 101 12 [3,1,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343529 : Forces 13 101 13 [3,1,0,6,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343530 : Forces 13 101 13 [3,1,12,6,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step343531 : Forces 13 101 13 [3,1,0,6,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343532 : Forces 13 101 13 [3,1,0,6,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247238 : Forces 13 101 12 [3,1,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343531⟩, True.intro⟩, step343532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343533 : Forces 13 101 13 [3,1,0,6,10,0,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343534 : Forces 13 101 13 [3,1,12,6,10,0,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step343535 : Forces 13 101 13 [3,1,0,6,10,12,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343536 : Forces 13 101 13 [3,1,0,6,10,0,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247239 : Forces 13 101 12 [3,1,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step343533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343534⟩, True.intro⟩, True.intro⟩, step343535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247240 : Forces 13 101 12 [3,1,0,6,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162026 : Forces 13 101 11 [3,1,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247237⟩, True.intro⟩, True.intro⟩, step247238⟩, True.intro⟩, step247239⟩, True.intro⟩, step247240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247241 : Forces 13 101 12 [3,1,0,6,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247242 : Forces 13 101 12 [3,1,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step343537 : Forces 13 101 13 [3,1,0,6,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343538 : Forces 13 101 13 [3,1,12,6,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343539 : Forces 13 101 13 [3,1,0,6,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343540 : Forces 13 101 13 [3,1,0,6,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247243 : Forces 13 101 12 [3,1,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step343537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343539⟩, True.intro⟩, step343540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247244 : Forces 13 101 12 [3,1,0,6,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247245 : Forces 13 101 12 [3,1,0,6,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162027 : Forces 13 101 11 [3,1,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247242⟩, True.intro⟩, step247243⟩, True.intro⟩, True.intro⟩, step247244⟩, True.intro⟩, step247245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247246 : Forces 13 101 12 [3,1,0,6,0,0,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247247 : Forces 13 101 12 [3,1,11,6,0,0,9,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step343541 : Forces 13 101 13 [3,1,0,6,11,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343542 : Forces 13 101 13 [3,1,12,6,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step401254 : Forces 13 101 14 [3,1,0,6,11,12,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401255 : Forces 13 101 14 [3,1,13,6,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step401256 : Forces 13 101 14 [3,1,0,6,11,12,9,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step343543 : Forces 13 101 13 [3,1,0,6,11,12,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343544 : Forces 13 101 13 [3,1,0,6,11,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247248 : Forces 13 101 12 [3,1,0,6,11,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343542⟩, True.intro⟩, True.intro⟩, step343543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343545 : Forces 13 101 13 [3,1,0,6,0,11,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343546 : Forces 13 101 13 [3,1,12,6,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343547 : Forces 13 101 13 [3,1,0,6,12,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step343548 : Forces 13 101 13 [3,1,0,6,0,11,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247249 : Forces 13 101 12 [3,1,0,6,0,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step343545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343546⟩, True.intro⟩, step343547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247250 : Forces 13 101 12 [3,1,0,6,0,0,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162028 : Forces 13 101 11 [3,1,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247247⟩, True.intro⟩, step247248⟩, step247249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247251 : Forces 13 101 12 [3,1,0,6,0,0,9,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step247252 : Forces 13 101 12 [3,1,11,6,0,0,9,0,8,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247253 : Forces 13 101 12 [3,1,0,6,11,0,9,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step343549 : Forces 13 101 13 [3,1,0,6,0,11,9,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343550 : Forces 13 101 13 [3,1,12,6,0,11,9,0,8,10,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step343551 : Forces 13 101 13 [3,1,0,6,12,11,9,0,8,10,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step343552 : Forces 13 101 13 [3,1,0,6,0,11,9,12,8,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step247254 : Forces 13 101 12 [3,1,0,6,0,11,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step343549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343550⟩, True.intro⟩, step343551⟩, True.intro⟩, True.intro⟩, step343552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343553 : Forces 13 101 13 [3,1,0,6,0,0,9,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step343554 : Forces 13 101 13 [3,1,12,6,0,0,9,11,8,10,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step343555 : Forces 13 101 13 [3,1,0,6,12,0,9,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step343556 : Forces 13 101 13 [3,1,0,6,0,12,9,11,8,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step247255 : Forces 13 101 12 [3,1,0,6,0,0,9,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step343553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343554⟩, True.intro⟩, step343555⟩, step343556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162029 : Forces 13 101 11 [3,1,0,6,0,0,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step247251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247252⟩, True.intro⟩, step247253⟩, step247254⟩, True.intro⟩, step247255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96889 : Forces 13 101 10 [3,1,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162025⟩, True.intro⟩, step162026⟩, step162027⟩, True.intro⟩, step162028⟩, True.intro⟩, step162029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162030 : Forces 13 101 11 [3,1,0,6,0,0,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162031 : Forces 13 101 11 [3,1,10,6,0,0,0,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step247256 : Forces 13 101 12 [3,1,0,6,10,0,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247257 : Forces 13 101 12 [3,1,11,6,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step343557 : Forces 13 101 13 [3,1,0,6,10,11,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343558 : Forces 13 101 13 [3,1,12,6,10,11,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step343559 : Forces 13 101 13 [3,1,0,6,10,11,12,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343560 : Forces 13 101 13 [3,1,0,6,10,11,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247258 : Forces 13 101 12 [3,1,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step343557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343559⟩, True.intro⟩, True.intro⟩, step343560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343561 : Forces 13 101 13 [3,1,0,6,10,0,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343562 : Forces 13 101 13 [3,1,12,6,10,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step343563 : Forces 13 101 13 [3,1,0,6,10,12,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343564 : Forces 13 101 13 [3,1,0,6,10,0,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247259 : Forces 13 101 12 [3,1,0,6,10,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step343561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343562⟩, True.intro⟩, True.intro⟩, step343563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247260 : Forces 13 101 12 [3,1,0,6,10,0,0,9,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162032 : Forces 13 101 11 [3,1,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247257⟩, True.intro⟩, True.intro⟩, step247258⟩, step247259⟩, True.intro⟩, True.intro⟩, step247260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247261 : Forces 13 101 12 [3,1,0,6,0,10,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247262 : Forces 13 101 12 [3,1,11,6,0,10,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step247263 : Forces 13 101 12 [3,1,0,6,11,10,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step343565 : Forces 13 101 13 [3,1,0,6,0,10,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step430983 : Forces 13 101 15 [3,1,12,6,0,10,11,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step430984 : Forces 13 101 15 [3,1,12,6,14,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step430985 : Forces 13 101 15 [3,1,12,6,0,10,11,9,8,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step401257 : Forces 13 101 14 [3,1,12,6,0,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step430983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343566 : Forces 13 101 13 [3,1,12,6,0,10,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401257
  decide +kernel

theorem step343567 : Forces 13 101 13 [3,1,0,6,12,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343568 : Forces 13 101 13 [3,1,0,6,0,10,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247264 : Forces 13 101 12 [3,1,0,6,0,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step343565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343566⟩, True.intro⟩, step343567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247265 : Forces 13 101 12 [3,1,0,6,0,10,0,9,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162033 : Forces 13 101 11 [3,1,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247262⟩, True.intro⟩, step247263⟩, True.intro⟩, step247264⟩, True.intro⟩, True.intro⟩, step247265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247266 : Forces 13 101 12 [3,1,0,6,0,0,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247267 : Forces 13 101 12 [3,1,11,6,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step247268 : Forces 13 101 12 [3,1,0,6,11,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step343569 : Forces 13 101 13 [3,1,0,6,0,11,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343570 : Forces 13 101 13 [3,1,12,6,0,11,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step401258 : Forces 13 101 14 [3,1,0,6,12,11,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401259 : Forces 13 101 14 [3,1,13,6,12,11,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step401260 : Forces 13 101 14 [3,1,0,6,12,11,10,9,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step343571 : Forces 13 101 13 [3,1,0,6,12,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343572 : Forces 13 101 13 [3,1,0,6,0,11,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247269 : Forces 13 101 12 [3,1,0,6,0,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step343569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343570⟩, True.intro⟩, step343571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247270 : Forces 13 101 12 [3,1,0,6,0,0,10,9,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162034 : Forces 13 101 11 [3,1,0,6,0,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247267⟩, True.intro⟩, step247268⟩, step247269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162035 : Forces 13 101 11 [3,1,0,6,0,0,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96890 : Forces 13 101 10 [3,1,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step162030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162031⟩, True.intro⟩, step162032⟩, step162033⟩, step162034⟩, True.intro⟩, True.intro⟩, step162035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162036 : Forces 13 101 11 [3,1,0,6,0,0,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step162037 : Forces 13 101 11 [3,1,10,6,0,0,0,0,8,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step162038 : Forces 13 101 11 [3,1,0,6,10,0,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step247271 : Forces 13 101 12 [3,1,0,6,0,10,0,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247272 : Forces 13 101 12 [3,1,11,6,0,10,0,0,8,9,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step247273 : Forces 13 101 12 [3,1,0,6,11,10,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step343573 : Forces 13 101 13 [3,1,0,6,0,10,11,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343574 : Forces 13 101 13 [3,1,12,6,0,10,11,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343575 : Forces 13 101 13 [3,1,0,6,12,10,11,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step343576 : Forces 13 101 13 [3,1,0,6,0,10,11,12,8,9,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step247274 : Forces 13 101 12 [3,1,0,6,0,10,11,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step343573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343574⟩, True.intro⟩, step343575⟩, True.intro⟩, True.intro⟩, step343576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247275 : Forces 13 101 12 [3,1,0,6,0,10,0,11,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162039 : Forces 13 101 11 [3,1,0,6,0,10,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step247271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247272⟩, True.intro⟩, step247273⟩, True.intro⟩, step247274⟩, step247275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247276 : Forces 13 101 12 [3,1,0,6,0,0,10,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step247277 : Forces 13 101 12 [3,1,11,6,0,0,10,0,8,9,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step247278 : Forces 13 101 12 [3,1,0,6,11,0,10,0,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step343577 : Forces 13 101 13 [3,1,0,6,0,11,10,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343578 : Forces 13 101 13 [3,1,12,6,0,11,10,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401261 : Forces 13 101 14 [3,1,0,6,12,11,10,0,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401262 : Forces 13 101 14 [3,1,13,6,12,11,10,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401263 : Forces 13 101 14 [3,1,0,6,12,11,10,13,8,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343579 : Forces 13 101 13 [3,1,0,6,12,11,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step401261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343580 : Forces 13 101 13 [3,1,0,6,0,11,10,12,8,9,5,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step247279 : Forces 13 101 12 [3,1,0,6,0,11,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step343577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343578⟩, True.intro⟩, step343579⟩, True.intro⟩, True.intro⟩, step343580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247280 : Forces 13 101 12 [3,1,0,6,0,0,10,11,8,9,5,2] [] Required := by
  refine priced 10002 [(714,p 0x89e39482c518820c2),(715,p 0x89e314824418820c2),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step162040 : Forces 13 101 11 [3,1,0,6,0,0,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step247276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247277⟩, True.intro⟩, step247278⟩, step247279⟩, True.intro⟩, step247280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162041 : Forces 13 101 11 [3,1,0,6,0,0,0,10,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step96891 : Forces 13 101 10 [3,1,0,6,0,0,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step162036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162037⟩, True.intro⟩, step162038⟩, step162039⟩, step162040⟩, step162041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47197 : Forces 13 101 9 [3,1,0,6,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step96885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96886⟩, True.intro⟩, step96887⟩, step96888⟩, step96889⟩, step96890⟩, True.intro⟩, step96891⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
