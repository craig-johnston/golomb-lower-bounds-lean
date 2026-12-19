import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96356 : Forces 13 101 10 [3,1,0,7,0,0,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step96357 : Forces 13 101 10 [3,1,9,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step161233 : Forces 13 101 11 [3,1,0,7,9,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step161234 : Forces 13 101 11 [3,1,10,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step246199 : Forces 13 101 12 [3,1,0,7,9,10,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246200 : Forces 13 101 12 [3,1,11,7,9,10,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step342289 : Forces 13 101 13 [3,1,0,7,9,10,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342290 : Forces 13 101 13 [3,1,12,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step400425 : Forces 13 101 14 [3,1,0,7,9,10,11,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400426 : Forces 13 101 14 [3,1,13,7,9,10,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400427 : Forces 13 101 14 [3,1,0,7,9,10,11,12,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342291 : Forces 13 101 13 [3,1,0,7,9,10,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step400425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400428 : Forces 13 101 14 [3,1,0,7,9,10,11,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step400429 : Forces 13 101 14 [3,1,13,7,9,10,11,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step400430 : Forces 13 101 14 [3,1,0,7,9,10,11,13,5,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step342292 : Forces 13 101 13 [3,1,0,7,9,10,11,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step400428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246201 : Forces 13 101 12 [3,1,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342291⟩, True.intro⟩, step342292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246202 : Forces 13 101 12 [3,1,0,7,9,10,0,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246203 : Forces 13 101 12 [3,1,0,7,9,10,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161235 : Forces 13 101 11 [3,1,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246201⟩, step246202⟩, True.intro⟩, step246203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246204 : Forces 13 101 12 [3,1,0,7,9,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246205 : Forces 13 101 12 [3,1,11,7,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step342293 : Forces 13 101 13 [3,1,0,7,9,11,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342294 : Forces 13 101 13 [3,1,12,7,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step342295 : Forces 13 101 13 [3,1,0,7,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342296 : Forces 13 101 13 [3,1,0,7,9,11,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246206 : Forces 13 101 12 [3,1,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342295⟩, True.intro⟩, step342296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246207 : Forces 13 101 12 [3,1,0,7,9,0,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246208 : Forces 13 101 12 [3,1,0,7,9,0,10,0,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161236 : Forces 13 101 11 [3,1,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246205⟩, True.intro⟩, True.intro⟩, step246206⟩, True.intro⟩, step246207⟩, True.intro⟩, step246208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246209 : Forces 13 101 12 [3,1,0,7,9,0,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246210 : Forces 13 101 12 [3,1,11,7,9,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342297 : Forces 13 101 13 [3,1,0,7,9,11,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342298 : Forces 13 101 13 [3,1,12,7,9,11,0,10,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step342299 : Forces 13 101 13 [3,1,0,7,9,11,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342300 : Forces 13 101 13 [3,1,0,7,9,11,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246211 : Forces 13 101 12 [3,1,0,7,9,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342299⟩, True.intro⟩, True.intro⟩, step342300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342301 : Forces 13 101 13 [3,1,0,7,9,0,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342302 : Forces 13 101 13 [3,1,12,7,9,0,11,10,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step342303 : Forces 13 101 13 [3,1,0,7,9,12,11,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342304 : Forces 13 101 13 [3,1,0,7,9,0,11,10,5,12,6,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step246212 : Forces 13 101 12 [3,1,0,7,9,0,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342302⟩, True.intro⟩, True.intro⟩, step342303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246213 : Forces 13 101 12 [3,1,0,7,9,0,0,10,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161237 : Forces 13 101 11 [3,1,0,7,9,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246210⟩, True.intro⟩, True.intro⟩, step246211⟩, step246212⟩, True.intro⟩, True.intro⟩, step246213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161238 : Forces 13 101 11 [3,1,0,7,9,0,0,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step96358 : Forces 13 101 10 [3,1,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161234⟩, True.intro⟩, True.intro⟩, step161235⟩, step161236⟩, step161237⟩, True.intro⟩, step161238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161239 : Forces 13 101 11 [3,1,0,7,0,9,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161240 : Forces 13 101 11 [3,1,10,7,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step246214 : Forces 13 101 12 [3,1,0,7,10,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246215 : Forces 13 101 12 [3,1,11,7,10,9,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step342305 : Forces 13 101 13 [3,1,0,7,10,9,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342306 : Forces 13 101 13 [3,1,12,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step342307 : Forces 13 101 13 [3,1,0,7,10,9,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342308 : Forces 13 101 13 [3,1,0,7,10,9,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246216 : Forces 13 101 12 [3,1,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342307⟩, True.intro⟩, step342308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342309 : Forces 13 101 13 [3,1,0,7,10,9,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342310 : Forces 13 101 13 [3,1,12,7,10,9,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400431 : Forces 13 101 14 [3,1,0,7,10,9,12,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400432 : Forces 13 101 14 [3,1,13,7,10,9,12,11,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step400433 : Forces 13 101 14 [3,1,0,7,10,9,12,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342311 : Forces 13 101 13 [3,1,0,7,10,9,12,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step400431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342312 : Forces 13 101 13 [3,1,0,7,10,9,0,11,5,12,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246217 : Forces 13 101 12 [3,1,0,7,10,9,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342311⟩, True.intro⟩, True.intro⟩, step342312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246218 : Forces 13 101 12 [3,1,0,7,10,9,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161241 : Forces 13 101 11 [3,1,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246216⟩, step246217⟩, True.intro⟩, step246218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246219 : Forces 13 101 12 [3,1,0,7,0,9,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246220 : Forces 13 101 12 [3,1,11,7,0,9,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step342313 : Forces 13 101 13 [3,1,0,7,11,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342314 : Forces 13 101 13 [3,1,12,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step342315 : Forces 13 101 13 [3,1,0,7,11,9,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342316 : Forces 13 101 13 [3,1,0,7,11,9,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246221 : Forces 13 101 12 [3,1,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342315⟩, True.intro⟩, step342316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342317 : Forces 13 101 13 [3,1,0,7,0,9,10,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342318 : Forces 13 101 13 [3,1,12,7,0,9,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342319 : Forces 13 101 13 [3,1,0,7,12,9,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342320 : Forces 13 101 13 [3,1,0,7,0,9,10,11,5,12,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step246222 : Forces 13 101 12 [3,1,0,7,0,9,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342318⟩, True.intro⟩, step342319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246223 : Forces 13 101 12 [3,1,0,7,0,9,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161242 : Forces 13 101 11 [3,1,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246220⟩, True.intro⟩, step246221⟩, True.intro⟩, True.intro⟩, step246222⟩, True.intro⟩, step246223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246224 : Forces 13 101 12 [3,1,0,7,0,9,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246225 : Forces 13 101 12 [3,1,11,7,0,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342321 : Forces 13 101 13 [3,1,0,7,11,9,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342322 : Forces 13 101 13 [3,1,12,7,11,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step342323 : Forces 13 101 13 [3,1,0,7,11,9,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342324 : Forces 13 101 13 [3,1,0,7,11,9,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246226 : Forces 13 101 12 [3,1,0,7,11,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342323⟩, True.intro⟩, True.intro⟩, step342324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342325 : Forces 13 101 13 [3,1,0,7,0,9,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342326 : Forces 13 101 13 [3,1,12,7,0,9,11,10,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step342327 : Forces 13 101 13 [3,1,0,7,12,9,11,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342328 : Forces 13 101 13 [3,1,0,7,0,9,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246227 : Forces 13 101 12 [3,1,0,7,0,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342326⟩, True.intro⟩, step342327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246228 : Forces 13 101 12 [3,1,0,7,0,9,0,10,5,11,6,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step161243 : Forces 13 101 11 [3,1,0,7,0,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246225⟩, True.intro⟩, step246226⟩, True.intro⟩, step246227⟩, True.intro⟩, True.intro⟩, step246228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161244 : Forces 13 101 11 [3,1,0,7,0,9,0,0,5,10,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x5d320e61e314824418820c2),(556,p 0x5511ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step96359 : Forces 13 101 10 [3,1,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161240⟩, True.intro⟩, step161241⟩, True.intro⟩, step161242⟩, step161243⟩, True.intro⟩, step161244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161245 : Forces 13 101 11 [3,1,0,7,0,0,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161246 : Forces 13 101 11 [3,1,10,7,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step246229 : Forces 13 101 12 [3,1,0,7,10,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246230 : Forces 13 101 12 [3,1,11,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step342329 : Forces 13 101 13 [3,1,0,7,10,11,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342330 : Forces 13 101 13 [3,1,12,7,10,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step342331 : Forces 13 101 13 [3,1,0,7,10,11,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342332 : Forces 13 101 13 [3,1,0,7,10,11,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246231 : Forces 13 101 12 [3,1,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342331⟩, True.intro⟩, step342332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342333 : Forces 13 101 13 [3,1,0,7,10,0,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342334 : Forces 13 101 13 [3,1,12,7,10,0,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400434 : Forces 13 101 14 [3,1,0,7,10,12,9,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400435 : Forces 13 101 14 [3,1,13,7,10,12,9,11,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step400436 : Forces 13 101 14 [3,1,0,7,10,12,9,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342335 : Forces 13 101 13 [3,1,0,7,10,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step400434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342336 : Forces 13 101 13 [3,1,0,7,10,0,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246232 : Forces 13 101 12 [3,1,0,7,10,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342334⟩, True.intro⟩, True.intro⟩, step342335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246233 : Forces 13 101 12 [3,1,0,7,10,0,9,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step161247 : Forces 13 101 11 [3,1,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246230⟩, True.intro⟩, True.intro⟩, step246231⟩, True.intro⟩, step246232⟩, True.intro⟩, step246233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246234 : Forces 13 101 12 [3,1,0,7,0,10,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246235 : Forces 13 101 12 [3,1,11,7,0,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step342337 : Forces 13 101 13 [3,1,0,7,11,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342338 : Forces 13 101 13 [3,1,12,7,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step342339 : Forces 13 101 13 [3,1,0,7,11,10,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342340 : Forces 13 101 13 [3,1,0,7,11,10,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246236 : Forces 13 101 12 [3,1,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342339⟩, True.intro⟩, step342340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342341 : Forces 13 101 13 [3,1,0,7,0,10,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342342 : Forces 13 101 13 [3,1,12,7,0,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342343 : Forces 13 101 13 [3,1,0,7,12,10,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step342344 : Forces 13 101 13 [3,1,0,7,0,10,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246237 : Forces 13 101 12 [3,1,0,7,0,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342342⟩, True.intro⟩, step342343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246238 : Forces 13 101 12 [3,1,0,7,0,10,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161248 : Forces 13 101 11 [3,1,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246235⟩, True.intro⟩, step246236⟩, True.intro⟩, True.intro⟩, step246237⟩, True.intro⟩, step246238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246239 : Forces 13 101 12 [3,1,0,7,0,0,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246240 : Forces 13 101 12 [3,1,11,7,0,0,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342345 : Forces 13 101 13 [3,1,0,7,11,0,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342346 : Forces 13 101 13 [3,1,12,7,11,0,9,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step400437 : Forces 13 101 14 [3,1,0,7,11,12,9,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400438 : Forces 13 101 14 [3,1,13,7,11,12,9,10,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step400439 : Forces 13 101 14 [3,1,0,7,11,12,9,10,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342347 : Forces 13 101 13 [3,1,0,7,11,12,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342348 : Forces 13 101 13 [3,1,0,7,11,0,9,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246241 : Forces 13 101 12 [3,1,0,7,11,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342346⟩, True.intro⟩, True.intro⟩, step342347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342349 : Forces 13 101 13 [3,1,0,7,0,11,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342350 : Forces 13 101 13 [3,1,12,7,0,11,9,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step342351 : Forces 13 101 13 [3,1,0,7,12,11,9,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342352 : Forces 13 101 13 [3,1,0,7,0,11,9,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246242 : Forces 13 101 12 [3,1,0,7,0,11,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342350⟩, True.intro⟩, step342351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246243 : Forces 13 101 12 [3,1,0,7,0,0,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161249 : Forces 13 101 11 [3,1,0,7,0,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246240⟩, True.intro⟩, step246241⟩, step246242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161250 : Forces 13 101 11 [3,1,0,7,0,0,9,0,5,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step96360 : Forces 13 101 10 [3,1,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161246⟩, True.intro⟩, step161247⟩, step161248⟩, True.intro⟩, step161249⟩, True.intro⟩, step161250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161251 : Forces 13 101 11 [3,1,0,7,0,0,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step161252 : Forces 13 101 11 [3,1,10,7,0,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step246244 : Forces 13 101 12 [3,1,0,7,10,0,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246245 : Forces 13 101 12 [3,1,11,7,10,0,0,9,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step342353 : Forces 13 101 13 [3,1,0,7,10,11,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342354 : Forces 13 101 13 [3,1,12,7,10,11,0,9,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step342355 : Forces 13 101 13 [3,1,0,7,10,11,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342356 : Forces 13 101 13 [3,1,0,7,10,11,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246246 : Forces 13 101 12 [3,1,0,7,10,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342355⟩, True.intro⟩, True.intro⟩, step342356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342357 : Forces 13 101 13 [3,1,0,7,10,0,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342358 : Forces 13 101 13 [3,1,12,7,10,0,11,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step400440 : Forces 13 101 14 [3,1,0,7,10,12,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400441 : Forces 13 101 14 [3,1,13,7,10,12,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400442 : Forces 13 101 14 [3,1,0,7,10,12,11,9,5,13,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step342359 : Forces 13 101 13 [3,1,0,7,10,12,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342360 : Forces 13 101 13 [3,1,0,7,10,0,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246247 : Forces 13 101 12 [3,1,0,7,10,0,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342358⟩, True.intro⟩, True.intro⟩, step342359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246248 : Forces 13 101 12 [3,1,0,7,10,0,0,9,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step161253 : Forces 13 101 11 [3,1,0,7,10,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246245⟩, True.intro⟩, True.intro⟩, step246246⟩, step246247⟩, True.intro⟩, True.intro⟩, step246248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246249 : Forces 13 101 12 [3,1,0,7,0,10,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246250 : Forces 13 101 12 [3,1,11,7,0,10,0,9,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c52452904c839868c520528c2944),(1,p 0xc94a4931ce61a2948),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step342361 : Forces 13 101 13 [3,1,0,7,11,10,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342362 : Forces 13 101 13 [3,1,12,7,11,10,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step342363 : Forces 13 101 13 [3,1,0,7,11,10,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step342364 : Forces 13 101 13 [3,1,0,7,11,10,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246251 : Forces 13 101 12 [3,1,0,7,11,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342363⟩, True.intro⟩, True.intro⟩, step342364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342365 : Forces 13 101 13 [3,1,0,7,0,10,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342366 : Forces 13 101 13 [3,1,12,7,0,10,11,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step400443 : Forces 13 101 14 [3,1,0,7,12,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400444 : Forces 13 101 14 [3,1,13,7,12,10,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400445 : Forces 13 101 14 [3,1,0,7,12,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342367 : Forces 13 101 13 [3,1,0,7,12,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342368 : Forces 13 101 13 [3,1,0,7,0,10,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246252 : Forces 13 101 12 [3,1,0,7,0,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342366⟩, True.intro⟩, step342367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246253 : Forces 13 101 12 [3,1,0,7,0,10,0,9,5,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161254 : Forces 13 101 11 [3,1,0,7,0,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246250⟩, True.intro⟩, step246251⟩, True.intro⟩, step246252⟩, True.intro⟩, True.intro⟩, step246253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246254 : Forces 13 101 12 [3,1,0,7,0,0,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246255 : Forces 13 101 12 [3,1,11,7,0,0,10,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step342369 : Forces 13 101 13 [3,1,0,7,11,0,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342370 : Forces 13 101 13 [3,1,12,7,11,0,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step400446 : Forces 13 101 14 [3,1,0,7,11,12,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400447 : Forces 13 101 14 [3,1,13,7,11,12,10,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400448 : Forces 13 101 14 [3,1,0,7,11,12,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step342371 : Forces 13 101 13 [3,1,0,7,11,12,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342372 : Forces 13 101 13 [3,1,0,7,11,0,10,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246256 : Forces 13 101 12 [3,1,0,7,11,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342370⟩, True.intro⟩, True.intro⟩, step342371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342373 : Forces 13 101 13 [3,1,0,7,0,11,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342374 : Forces 13 101 13 [3,1,12,7,0,11,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step342375 : Forces 13 101 13 [3,1,0,7,12,11,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342376 : Forces 13 101 13 [3,1,0,7,0,11,10,9,5,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step246257 : Forces 13 101 12 [3,1,0,7,0,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342374⟩, True.intro⟩, step342375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246258 : Forces 13 101 12 [3,1,0,7,0,0,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161255 : Forces 13 101 11 [3,1,0,7,0,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246255⟩, True.intro⟩, step246256⟩, step246257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161256 : Forces 13 101 11 [3,1,0,7,0,0,0,9,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96361 : Forces 13 101 10 [3,1,0,7,0,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step161251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161252⟩, True.intro⟩, step161253⟩, step161254⟩, step161255⟩, True.intro⟩, True.intro⟩, step161256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96362 : Forces 13 101 10 [3,1,0,7,0,0,0,0,5,9,6,2] [] Required := by
  refine priced 5 [(1,p 0xaa679e314824418818c2)] ?_
  decide +kernel

theorem step47002 : Forces 13 101 9 [3,1,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step96356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96357⟩, True.intro⟩, step96358⟩, step96359⟩, step96360⟩, step96361⟩, True.intro⟩, step96362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20501 : Forces 13 101 8 [3,1,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47002
  decide +kernel

end Pure13L101
