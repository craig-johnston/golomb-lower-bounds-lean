import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62645 : Forces 13 101 10 [1,3,0,7,0,0,5,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62646 : Forces 13 101 10 [1,3,9,7,0,0,5,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step115534 : Forces 13 101 11 [1,3,0,7,9,0,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115535 : Forces 13 101 11 [1,3,10,7,9,0,5,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step183486 : Forces 13 101 12 [1,3,0,7,9,10,5,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step183487 : Forces 13 101 12 [1,3,11,7,9,10,5,0,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183488 : Forces 13 101 12 [1,3,0,7,9,10,5,11,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step271231 : Forces 13 101 13 [1,3,0,7,9,10,5,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271232 : Forces 13 101 13 [1,3,12,7,9,10,5,0,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step359359 : Forces 13 101 14 [1,3,0,7,9,10,5,12,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359360 : Forces 13 101 14 [1,3,13,7,9,10,5,12,11,0,2,6] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step359361 : Forces 13 101 14 [1,3,0,7,9,10,5,12,11,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271233 : Forces 13 101 13 [1,3,0,7,9,10,5,12,11,0,2,6] [] Required := by
  refine splitGap ?_ step359359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271234 : Forces 13 101 13 [1,3,0,7,9,10,5,0,11,12,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step183489 : Forces 13 101 12 [1,3,0,7,9,10,5,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step271231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271233⟩, True.intro⟩, step271234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183490 : Forces 13 101 12 [1,3,0,7,9,10,5,0,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115536 : Forces 13 101 11 [1,3,0,7,9,10,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step183486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183488⟩, step183489⟩, step183490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183491 : Forces 13 101 12 [1,3,0,7,9,0,5,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183492 : Forces 13 101 12 [1,3,11,7,9,0,5,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183493 : Forces 13 101 12 [1,3,0,7,9,11,5,10,0,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183494 : Forces 13 101 12 [1,3,0,7,9,0,5,10,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step271235 : Forces 13 101 13 [1,3,0,7,9,0,5,10,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271236 : Forces 13 101 13 [1,3,12,7,9,0,5,10,0,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step409281 : Forces 13 101 15 [1,3,0,7,9,12,5,10,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409282 : Forces 13 101 15 [1,3,14,7,9,12,5,10,0,11,2,6] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step409283 : Forces 13 101 15 [1,3,0,7,9,12,5,10,14,11,2,6] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step359362 : Forces 13 101 14 [1,3,0,7,9,12,5,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step409281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271237 : Forces 13 101 13 [1,3,0,7,9,12,5,10,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359362
  decide +kernel

theorem step271238 : Forces 13 101 13 [1,3,0,7,9,0,5,10,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step183495 : Forces 13 101 12 [1,3,0,7,9,0,5,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step271235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271236⟩, True.intro⟩, True.intro⟩, step271237⟩, True.intro⟩, True.intro⟩, step271238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115537 : Forces 13 101 11 [1,3,0,7,9,0,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183492⟩, True.intro⟩, True.intro⟩, step183493⟩, True.intro⟩, True.intro⟩, step183494⟩, step183495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183496 : Forces 13 101 12 [1,3,0,7,9,0,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183497 : Forces 13 101 12 [1,3,11,7,9,0,5,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step183498 : Forces 13 101 12 [1,3,0,7,9,11,5,0,10,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183499 : Forces 13 101 12 [1,3,0,7,9,0,5,11,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step271239 : Forces 13 101 13 [1,3,0,7,9,0,5,0,10,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step271240 : Forces 13 101 13 [1,3,12,7,9,0,5,0,10,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step271241 : Forces 13 101 13 [1,3,0,7,9,12,5,0,10,11,2,6] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step271242 : Forces 13 101 13 [1,3,0,7,9,0,5,12,10,11,2,6] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step183500 : Forces 13 101 12 [1,3,0,7,9,0,5,0,10,11,2,6] [] Required := by
  refine splitGap ?_ step271239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271240⟩, True.intro⟩, True.intro⟩, step271241⟩, True.intro⟩, step271242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115538 : Forces 13 101 11 [1,3,0,7,9,0,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183497⟩, True.intro⟩, True.intro⟩, step183498⟩, True.intro⟩, step183499⟩, True.intro⟩, step183500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183501 : Forces 13 101 12 [1,3,0,7,9,0,5,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183502 : Forces 13 101 12 [1,3,11,7,9,0,5,0,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step183503 : Forces 13 101 12 [1,3,0,7,9,11,5,0,0,10,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183504 : Forces 13 101 12 [1,3,0,7,9,0,5,11,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step359363 : Forces 13 101 14 [1,3,0,7,9,0,5,0,11,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step359364 : Forces 13 101 14 [1,3,13,7,9,0,5,0,11,10,2,6] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step359365 : Forces 13 101 14 [1,3,0,7,9,13,5,0,11,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step359366 : Forces 13 101 14 [1,3,0,7,9,0,5,13,11,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step271243 : Forces 13 101 13 [1,3,0,7,9,0,5,0,11,10,2,6] [] Required := by
  refine splitGap ?_ step359363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359364⟩, True.intro⟩, True.intro⟩, step359365⟩, True.intro⟩, step359366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183505 : Forces 13 101 12 [1,3,0,7,9,0,5,0,11,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271243
  decide +kernel

theorem step115539 : Forces 13 101 11 [1,3,0,7,9,0,5,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step183501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183502⟩, True.intro⟩, True.intro⟩, step183503⟩, True.intro⟩, step183504⟩, step183505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62647 : Forces 13 101 10 [1,3,0,7,9,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115535⟩, True.intro⟩, True.intro⟩, step115536⟩, True.intro⟩, step115537⟩, step115538⟩, step115539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115540 : Forces 13 101 11 [1,3,0,7,0,9,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115541 : Forces 13 101 11 [1,3,10,7,0,9,5,0,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183506 : Forces 13 101 12 [1,3,0,7,10,9,5,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step183507 : Forces 13 101 12 [1,3,11,7,10,9,5,0,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271244 : Forces 13 101 13 [1,3,0,7,10,9,5,11,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271245 : Forces 13 101 13 [1,3,12,7,10,9,5,11,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271246 : Forces 13 101 13 [1,3,0,7,10,9,5,11,12,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271247 : Forces 13 101 13 [1,3,0,7,10,9,5,11,0,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183508 : Forces 13 101 12 [1,3,0,7,10,9,5,11,0,0,2,6] [] Required := by
  refine splitGap ?_ step271244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271246⟩, step271247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271248 : Forces 13 101 13 [1,3,0,7,10,9,5,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271249 : Forces 13 101 13 [1,3,12,7,10,9,5,0,11,0,2,6] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step271250 : Forces 13 101 13 [1,3,0,7,10,9,5,12,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step271251 : Forces 13 101 13 [1,3,0,7,10,9,5,0,11,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183509 : Forces 13 101 12 [1,3,0,7,10,9,5,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step271248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271250⟩, True.intro⟩, step271251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183510 : Forces 13 101 12 [1,3,0,7,10,9,5,0,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115542 : Forces 13 101 11 [1,3,0,7,10,9,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step183506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183508⟩, step183509⟩, step183510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183511 : Forces 13 101 12 [1,3,0,7,0,9,5,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183512 : Forces 13 101 12 [1,3,11,7,0,9,5,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271252 : Forces 13 101 13 [1,3,0,7,11,9,5,10,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271253 : Forces 13 101 13 [1,3,12,7,11,9,5,10,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271254 : Forces 13 101 13 [1,3,0,7,11,9,5,10,12,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271255 : Forces 13 101 13 [1,3,0,7,11,9,5,10,0,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183513 : Forces 13 101 12 [1,3,0,7,11,9,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step271252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271254⟩, step271255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271256 : Forces 13 101 13 [1,3,0,7,0,9,5,10,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271257 : Forces 13 101 13 [1,3,12,7,0,9,5,10,11,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271258 : Forces 13 101 13 [1,3,0,7,12,9,5,10,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271259 : Forces 13 101 13 [1,3,0,7,0,9,5,10,11,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183514 : Forces 13 101 12 [1,3,0,7,0,9,5,10,11,0,2,6] [] Required := by
  refine splitGap ?_ step271256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271257⟩, True.intro⟩, step271258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271260 : Forces 13 101 13 [1,3,0,7,0,9,5,10,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271261 : Forces 13 101 13 [1,3,12,7,0,9,5,10,0,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step271262 : Forces 13 101 13 [1,3,0,7,12,9,5,10,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step271263 : Forces 13 101 13 [1,3,0,7,0,9,5,10,12,11,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step183515 : Forces 13 101 12 [1,3,0,7,0,9,5,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step271260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271261⟩, True.intro⟩, step271262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115543 : Forces 13 101 11 [1,3,0,7,0,9,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183512⟩, True.intro⟩, step183513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183514⟩, step183515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183516 : Forces 13 101 12 [1,3,0,7,0,9,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183517 : Forces 13 101 12 [1,3,11,7,0,9,5,0,10,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271264 : Forces 13 101 13 [1,3,0,7,11,9,5,0,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271265 : Forces 13 101 13 [1,3,12,7,11,9,5,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step271266 : Forces 13 101 13 [1,3,0,7,11,9,5,12,10,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271267 : Forces 13 101 13 [1,3,0,7,11,9,5,0,10,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183518 : Forces 13 101 12 [1,3,0,7,11,9,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step271264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271266⟩, True.intro⟩, step271267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271268 : Forces 13 101 13 [1,3,0,7,0,9,5,11,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271269 : Forces 13 101 13 [1,3,12,7,0,9,5,11,10,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271270 : Forces 13 101 13 [1,3,0,7,12,9,5,11,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271271 : Forces 13 101 13 [1,3,0,7,0,9,5,11,10,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183519 : Forces 13 101 12 [1,3,0,7,0,9,5,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step271268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271269⟩, True.intro⟩, step271270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183520 : Forces 13 101 12 [1,3,0,7,0,9,5,0,10,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115544 : Forces 13 101 11 [1,3,0,7,0,9,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183517⟩, True.intro⟩, step183518⟩, True.intro⟩, True.intro⟩, step183519⟩, True.intro⟩, step183520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183521 : Forces 13 101 12 [1,3,0,7,0,9,5,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step183522 : Forces 13 101 12 [1,3,11,7,0,9,5,0,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step183523 : Forces 13 101 12 [1,3,0,7,11,9,5,0,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step359367 : Forces 13 101 14 [1,3,0,7,0,9,5,11,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359368 : Forces 13 101 14 [1,3,13,7,0,9,5,11,0,10,2,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step434459 : Forces 13 101 16 [1,3,0,7,13,9,5,11,0,10,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434460 : Forces 13 101 16 [1,3,15,7,13,9,5,11,0,10,2,6] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434461 : Forces 13 101 16 [1,3,0,7,13,9,5,11,15,10,2,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step409284 : Forces 13 101 15 [1,3,0,7,13,9,5,11,0,10,2,6] [] Required := by
  refine splitGap ?_ step434459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359369 : Forces 13 101 14 [1,3,0,7,13,9,5,11,0,10,2,6] [] Required := by
  refine advance 5 7 ?_ step409284
  decide +kernel

theorem step359370 : Forces 13 101 14 [1,3,0,7,0,9,5,11,13,10,2,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step271272 : Forces 13 101 13 [1,3,0,7,0,9,5,11,0,10,2,6] [] Required := by
  refine splitGap ?_ step359367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359368⟩, True.intro⟩, step359369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183524 : Forces 13 101 12 [1,3,0,7,0,9,5,11,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271272
  decide +kernel

theorem step183525 : Forces 13 101 12 [1,3,0,7,0,9,5,0,11,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115545 : Forces 13 101 11 [1,3,0,7,0,9,5,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step183521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183522⟩, True.intro⟩, step183523⟩, True.intro⟩, True.intro⟩, step183524⟩, step183525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62648 : Forces 13 101 10 [1,3,0,7,0,9,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115541⟩, True.intro⟩, step115542⟩, True.intro⟩, True.intro⟩, step115543⟩, step115544⟩, step115545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115546 : Forces 13 101 11 [1,3,0,7,0,0,5,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115547 : Forces 13 101 11 [1,3,10,7,0,0,5,9,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step183526 : Forces 13 101 12 [1,3,0,7,10,0,5,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183527 : Forces 13 101 12 [1,3,11,7,10,0,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271273 : Forces 13 101 13 [1,3,0,7,10,11,5,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271274 : Forces 13 101 13 [1,3,12,7,10,11,5,9,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271275 : Forces 13 101 13 [1,3,0,7,10,11,5,9,12,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271276 : Forces 13 101 13 [1,3,0,7,10,11,5,9,0,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183528 : Forces 13 101 12 [1,3,0,7,10,11,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step271273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271275⟩, step271276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183529 : Forces 13 101 12 [1,3,0,7,10,0,5,9,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step271277 : Forces 13 101 13 [1,3,0,7,10,0,5,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271278 : Forces 13 101 13 [1,3,12,7,10,0,5,9,0,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step271279 : Forces 13 101 13 [1,3,0,7,10,12,5,9,0,11,2,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step271280 : Forces 13 101 13 [1,3,0,7,10,0,5,9,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step183530 : Forces 13 101 12 [1,3,0,7,10,0,5,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step271277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271278⟩, True.intro⟩, True.intro⟩, step271279⟩, True.intro⟩, True.intro⟩, step271280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115548 : Forces 13 101 11 [1,3,0,7,10,0,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183527⟩, True.intro⟩, True.intro⟩, step183528⟩, True.intro⟩, True.intro⟩, step183529⟩, step183530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183531 : Forces 13 101 12 [1,3,0,7,0,10,5,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183532 : Forces 13 101 12 [1,3,11,7,0,10,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271281 : Forces 13 101 13 [1,3,0,7,11,10,5,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271282 : Forces 13 101 13 [1,3,12,7,11,10,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271283 : Forces 13 101 13 [1,3,0,7,11,10,5,9,12,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271284 : Forces 13 101 13 [1,3,0,7,11,10,5,9,0,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183533 : Forces 13 101 12 [1,3,0,7,11,10,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step271281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271283⟩, step271284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271285 : Forces 13 101 13 [1,3,0,7,0,10,5,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271286 : Forces 13 101 13 [1,3,12,7,0,10,5,9,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step359371 : Forces 13 101 14 [1,3,0,7,12,10,5,9,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359372 : Forces 13 101 14 [1,3,13,7,12,10,5,9,11,0,2,6] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359373 : Forces 13 101 14 [1,3,0,7,12,10,5,9,11,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271287 : Forces 13 101 13 [1,3,0,7,12,10,5,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step359371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271288 : Forces 13 101 13 [1,3,0,7,0,10,5,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183534 : Forces 13 101 12 [1,3,0,7,0,10,5,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step271285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271286⟩, True.intro⟩, step271287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271289 : Forces 13 101 13 [1,3,0,7,0,10,5,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271290 : Forces 13 101 13 [1,3,12,7,0,10,5,9,0,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step271291 : Forces 13 101 13 [1,3,0,7,12,10,5,9,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step271292 : Forces 13 101 13 [1,3,0,7,0,10,5,9,12,11,2,6] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step183535 : Forces 13 101 12 [1,3,0,7,0,10,5,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step271289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271290⟩, True.intro⟩, step271291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115549 : Forces 13 101 11 [1,3,0,7,0,10,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183532⟩, True.intro⟩, step183533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183534⟩, step183535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183536 : Forces 13 101 12 [1,3,0,7,0,0,5,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step183537 : Forces 13 101 12 [1,3,11,7,0,0,5,9,10,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183538 : Forces 13 101 12 [1,3,0,7,11,0,5,9,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step271293 : Forces 13 101 13 [1,3,0,7,0,11,5,9,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271294 : Forces 13 101 13 [1,3,12,7,0,11,5,9,10,0,2,6] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step271295 : Forces 13 101 13 [1,3,0,7,12,11,5,9,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271296 : Forces 13 101 13 [1,3,0,7,0,11,5,9,10,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183539 : Forces 13 101 12 [1,3,0,7,0,11,5,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step271293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271294⟩, True.intro⟩, step271295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183540 : Forces 13 101 12 [1,3,0,7,0,0,5,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115550 : Forces 13 101 11 [1,3,0,7,0,0,5,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step183536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183537⟩, True.intro⟩, step183538⟩, step183539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183541 : Forces 13 101 12 [1,3,0,7,0,0,5,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step183542 : Forces 13 101 12 [1,3,11,7,0,0,5,9,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step183543 : Forces 13 101 12 [1,3,0,7,11,0,5,9,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step359374 : Forces 13 101 14 [1,3,0,7,0,11,5,9,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359375 : Forces 13 101 14 [1,3,13,7,0,11,5,9,0,10,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step434462 : Forces 13 101 16 [1,3,0,7,13,11,5,9,0,10,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434463 : Forces 13 101 16 [1,3,15,7,13,11,5,9,0,10,2,6] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434464 : Forces 13 101 16 [1,3,0,7,13,11,5,9,15,10,2,6] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step409285 : Forces 13 101 15 [1,3,0,7,13,11,5,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step434462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359376 : Forces 13 101 14 [1,3,0,7,13,11,5,9,0,10,2,6] [] Required := by
  refine advance 6 8 ?_ step409285
  decide +kernel

theorem step359377 : Forces 13 101 14 [1,3,0,7,0,11,5,9,13,10,2,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step271297 : Forces 13 101 13 [1,3,0,7,0,11,5,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step359374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359375⟩, True.intro⟩, step359376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183544 : Forces 13 101 12 [1,3,0,7,0,11,5,9,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271297
  decide +kernel

theorem step183545 : Forces 13 101 12 [1,3,0,7,0,0,5,9,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115551 : Forces 13 101 11 [1,3,0,7,0,0,5,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step183541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183542⟩, True.intro⟩, step183543⟩, step183544⟩, True.intro⟩, True.intro⟩, step183545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62649 : Forces 13 101 10 [1,3,0,7,0,0,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115547⟩, True.intro⟩, step115548⟩, step115549⟩, True.intro⟩, True.intro⟩, step115550⟩, step115551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115552 : Forces 13 101 11 [1,3,0,7,0,0,5,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115553 : Forces 13 101 11 [1,3,10,7,0,0,5,0,9,0,2,6] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step183546 : Forces 13 101 12 [1,3,0,7,10,0,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183547 : Forces 13 101 12 [1,3,11,7,10,0,5,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step271298 : Forces 13 101 13 [1,3,0,7,10,11,5,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271299 : Forces 13 101 13 [1,3,12,7,10,11,5,0,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271300 : Forces 13 101 13 [1,3,0,7,10,11,5,12,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271301 : Forces 13 101 13 [1,3,0,7,10,11,5,0,9,12,2,6] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step183548 : Forces 13 101 12 [1,3,0,7,10,11,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step271298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271300⟩, True.intro⟩, step271301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183549 : Forces 13 101 12 [1,3,0,7,10,0,5,11,9,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271302 : Forces 13 101 13 [1,3,0,7,10,0,5,0,9,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step271303 : Forces 13 101 13 [1,3,12,7,10,0,5,0,9,11,2,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step271304 : Forces 13 101 13 [1,3,0,7,10,12,5,0,9,11,2,6] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step271305 : Forces 13 101 13 [1,3,0,7,10,0,5,12,9,11,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step183550 : Forces 13 101 12 [1,3,0,7,10,0,5,0,9,11,2,6] [] Required := by
  refine splitGap ?_ step271302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271303⟩, True.intro⟩, True.intro⟩, step271304⟩, True.intro⟩, step271305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115554 : Forces 13 101 11 [1,3,0,7,10,0,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183547⟩, True.intro⟩, True.intro⟩, step183548⟩, True.intro⟩, step183549⟩, True.intro⟩, step183550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183551 : Forces 13 101 12 [1,3,0,7,0,10,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183552 : Forces 13 101 12 [1,3,11,7,0,10,5,0,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271306 : Forces 13 101 13 [1,3,0,7,11,10,5,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271307 : Forces 13 101 13 [1,3,12,7,11,10,5,0,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271308 : Forces 13 101 13 [1,3,0,7,11,10,5,12,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step271309 : Forces 13 101 13 [1,3,0,7,11,10,5,0,9,12,2,6] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step183553 : Forces 13 101 12 [1,3,0,7,11,10,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step271306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271308⟩, True.intro⟩, step271309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271310 : Forces 13 101 13 [1,3,0,7,0,10,5,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271311 : Forces 13 101 13 [1,3,12,7,0,10,5,11,9,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step359378 : Forces 13 101 14 [1,3,0,7,12,10,5,11,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359379 : Forces 13 101 14 [1,3,13,7,12,10,5,11,9,0,2,6] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step359380 : Forces 13 101 14 [1,3,0,7,12,10,5,11,9,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271312 : Forces 13 101 13 [1,3,0,7,12,10,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step359378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271313 : Forces 13 101 13 [1,3,0,7,0,10,5,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183554 : Forces 13 101 12 [1,3,0,7,0,10,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step271310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271311⟩, True.intro⟩, step271312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183555 : Forces 13 101 12 [1,3,0,7,0,10,5,0,9,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115555 : Forces 13 101 11 [1,3,0,7,0,10,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183552⟩, True.intro⟩, step183553⟩, True.intro⟩, True.intro⟩, step183554⟩, True.intro⟩, step183555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183556 : Forces 13 101 12 [1,3,0,7,0,0,5,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step183557 : Forces 13 101 12 [1,3,11,7,0,0,5,10,9,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183558 : Forces 13 101 12 [1,3,0,7,11,0,5,10,9,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271314 : Forces 13 101 13 [1,3,0,7,0,11,5,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271315 : Forces 13 101 13 [1,3,12,7,0,11,5,10,9,0,2,6] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step271316 : Forces 13 101 13 [1,3,0,7,12,11,5,10,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271317 : Forces 13 101 13 [1,3,0,7,0,11,5,10,9,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183559 : Forces 13 101 12 [1,3,0,7,0,11,5,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step271314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271315⟩, True.intro⟩, step271316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183560 : Forces 13 101 12 [1,3,0,7,0,0,5,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115556 : Forces 13 101 11 [1,3,0,7,0,0,5,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step183556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183557⟩, True.intro⟩, step183558⟩, step183559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115557 : Forces 13 101 11 [1,3,0,7,0,0,5,0,9,10,2,6] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step62650 : Forces 13 101 10 [1,3,0,7,0,0,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115553⟩, True.intro⟩, step115554⟩, step115555⟩, True.intro⟩, step115556⟩, True.intro⟩, step115557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115558 : Forces 13 101 11 [1,3,0,7,0,0,5,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115559 : Forces 13 101 11 [1,3,10,7,0,0,5,0,0,9,2,6] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step115560 : Forces 13 101 11 [1,3,0,7,10,0,5,0,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step271318 : Forces 13 101 13 [1,3,0,7,0,10,5,0,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step271319 : Forces 13 101 13 [1,3,12,7,0,10,5,0,0,9,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step359381 : Forces 13 101 14 [1,3,0,7,12,10,5,0,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step359382 : Forces 13 101 14 [1,3,13,7,12,10,5,0,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409286 : Forces 13 101 15 [1,3,0,7,12,10,5,13,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409287 : Forces 13 101 15 [1,3,14,7,12,10,5,13,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409288 : Forces 13 101 15 [1,3,0,7,12,10,5,13,14,9,2,6] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step359383 : Forces 13 101 14 [1,3,0,7,12,10,5,13,0,9,2,6] [] Required := by
  refine splitGap ?_ step409286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359384 : Forces 13 101 14 [1,3,0,7,12,10,5,0,13,9,2,6] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step271320 : Forces 13 101 13 [1,3,0,7,12,10,5,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step359381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359383⟩, step359384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271321 : Forces 13 101 13 [1,3,0,7,0,10,5,12,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step271322 : Forces 13 101 13 [1,3,0,7,0,10,5,0,12,9,2,6] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step183561 : Forces 13 101 12 [1,3,0,7,0,10,5,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step271318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271319⟩, True.intro⟩, step271320⟩, True.intro⟩, True.intro⟩, step271321⟩, step271322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115561 : Forces 13 101 11 [1,3,0,7,0,10,5,0,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183561
  decide +kernel

theorem step271323 : Forces 13 101 13 [1,3,0,7,0,0,5,10,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step271324 : Forces 13 101 13 [1,3,12,7,0,0,5,10,0,9,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step359385 : Forces 13 101 14 [1,3,0,7,12,0,5,10,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359386 : Forces 13 101 14 [1,3,13,7,12,0,5,10,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409289 : Forces 13 101 15 [1,3,0,7,12,13,5,10,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409290 : Forces 13 101 15 [1,3,14,7,12,13,5,10,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409291 : Forces 13 101 15 [1,3,0,7,12,13,5,10,14,9,2,6] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step359387 : Forces 13 101 14 [1,3,0,7,12,13,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step409289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359388 : Forces 13 101 14 [1,3,0,7,12,0,5,10,13,9,2,6] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step271325 : Forces 13 101 13 [1,3,0,7,12,0,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step359385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359386⟩, True.intro⟩, True.intro⟩, step359387⟩, True.intro⟩, True.intro⟩, step359388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271326 : Forces 13 101 13 [1,3,0,7,0,12,5,10,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step271327 : Forces 13 101 13 [1,3,0,7,0,0,5,10,12,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step183562 : Forces 13 101 12 [1,3,0,7,0,0,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step271323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271324⟩, True.intro⟩, step271325⟩, step271326⟩, True.intro⟩, True.intro⟩, step271327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115562 : Forces 13 101 11 [1,3,0,7,0,0,5,10,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183562
  decide +kernel

theorem step115563 : Forces 13 101 11 [1,3,0,7,0,0,5,0,10,9,2,6] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step62651 : Forces 13 101 10 [1,3,0,7,0,0,5,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step115558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115559⟩, True.intro⟩, step115560⟩, step115561⟩, True.intro⟩, step115562⟩, step115563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29452 : Forces 13 101 9 [1,3,0,7,0,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62646⟩, True.intro⟩, step62647⟩, step62648⟩, True.intro⟩, step62649⟩, step62650⟩, step62651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13550 : Forces 13 101 8 [1,3,0,7,0,0,5,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29452
  decide +kernel

end Pure13L101
