import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148694 : Forces 13 101 11 [1,6,0,4,0,0,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step226494 : Forces 13 101 12 [1,6,10,4,0,0,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step226495 : Forces 13 101 12 [1,6,10,4,11,0,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step319410 : Forces 13 101 13 [1,6,10,4,0,11,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319411 : Forces 13 101 13 [1,6,10,4,12,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step319412 : Forces 13 101 13 [1,6,10,4,0,11,8,12,9,0,3,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step319413 : Forces 13 101 13 [1,6,10,4,0,11,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step226496 : Forces 13 101 12 [1,6,10,4,0,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319411⟩, True.intro⟩, True.intro⟩, step319412⟩, True.intro⟩, step319413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226497 : Forces 13 101 12 [1,6,10,4,0,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step226498 : Forces 13 101 12 [1,6,10,4,0,0,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step148695 : Forces 13 101 11 [1,6,10,4,0,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226495⟩, step226496⟩, True.intro⟩, step226497⟩, True.intro⟩, step226498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226499 : Forces 13 101 12 [1,6,0,4,10,0,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226500 : Forces 13 101 12 [1,6,11,4,10,0,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step319414 : Forces 13 101 13 [1,6,0,4,10,11,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319415 : Forces 13 101 13 [1,6,12,4,10,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319416 : Forces 13 101 13 [1,6,0,4,10,11,8,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319417 : Forces 13 101 13 [1,6,0,4,10,11,8,0,9,12,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step226501 : Forces 13 101 12 [1,6,0,4,10,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319416⟩, True.intro⟩, step319417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319418 : Forces 13 101 13 [1,6,0,4,10,0,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319419 : Forces 13 101 13 [1,6,12,4,10,0,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319420 : Forces 13 101 13 [1,6,0,4,10,12,8,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step388163 : Forces 13 101 14 [1,6,0,4,10,0,8,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step388164 : Forces 13 101 14 [1,6,13,4,10,0,8,11,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388165 : Forces 13 101 14 [1,6,0,4,10,13,8,11,9,12,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step319421 : Forces 13 101 13 [1,6,0,4,10,0,8,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step388163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388164⟩, True.intro⟩, True.intro⟩, step388165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226502 : Forces 13 101 12 [1,6,0,4,10,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319419⟩, True.intro⟩, True.intro⟩, step319420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226503 : Forces 13 101 12 [1,6,0,4,10,0,8,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148696 : Forces 13 101 11 [1,6,0,4,10,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226500⟩, True.intro⟩, True.intro⟩, step226501⟩, True.intro⟩, step226502⟩, True.intro⟩, step226503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226504 : Forces 13 101 12 [1,6,0,4,0,10,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step226505 : Forces 13 101 12 [1,6,11,4,0,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step319422 : Forces 13 101 13 [1,6,0,4,11,10,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319423 : Forces 13 101 13 [1,6,12,4,11,10,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step319424 : Forces 13 101 13 [1,6,0,4,11,10,8,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319425 : Forces 13 101 13 [1,6,0,4,11,10,8,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226506 : Forces 13 101 12 [1,6,0,4,11,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319424⟩, True.intro⟩, step319425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319426 : Forces 13 101 13 [1,6,0,4,0,10,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319427 : Forces 13 101 13 [1,6,12,4,0,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step388166 : Forces 13 101 14 [1,6,0,4,12,10,8,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388167 : Forces 13 101 14 [1,6,13,4,12,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388168 : Forces 13 101 14 [1,6,0,4,12,10,8,11,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319428 : Forces 13 101 13 [1,6,0,4,12,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388169 : Forces 13 101 14 [1,6,0,4,0,10,8,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388170 : Forces 13 101 14 [1,6,13,4,0,10,8,11,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388171 : Forces 13 101 14 [1,6,0,4,13,10,8,11,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step319429 : Forces 13 101 13 [1,6,0,4,0,10,8,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step388169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388170⟩, True.intro⟩, step388171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226507 : Forces 13 101 12 [1,6,0,4,0,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319427⟩, True.intro⟩, step319428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319430 : Forces 13 101 13 [1,6,0,4,0,10,8,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319431 : Forces 13 101 13 [1,6,12,4,0,10,8,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319432 : Forces 13 101 13 [1,6,0,4,12,10,8,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319433 : Forces 13 101 13 [1,6,0,4,0,10,8,12,9,11,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step226508 : Forces 13 101 12 [1,6,0,4,0,10,8,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step319430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319431⟩, True.intro⟩, step319432⟩, True.intro⟩, True.intro⟩, step319433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148697 : Forces 13 101 11 [1,6,0,4,0,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226505⟩, True.intro⟩, step226506⟩, True.intro⟩, True.intro⟩, step226507⟩, True.intro⟩, step226508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226509 : Forces 13 101 12 [1,6,0,4,0,0,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226510 : Forces 13 101 12 [1,6,11,4,0,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step319434 : Forces 13 101 13 [1,6,0,4,11,0,8,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319435 : Forces 13 101 13 [1,6,12,4,11,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319436 : Forces 13 101 13 [1,6,0,4,11,12,8,10,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319437 : Forces 13 101 13 [1,6,0,4,11,0,8,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226511 : Forces 13 101 12 [1,6,0,4,11,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step319434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319435⟩, True.intro⟩, True.intro⟩, step319436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226512 : Forces 13 101 12 [1,6,0,4,0,11,8,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319438 : Forces 13 101 13 [1,6,0,4,0,0,8,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step319439 : Forces 13 101 13 [1,6,12,4,0,0,8,10,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319440 : Forces 13 101 13 [1,6,0,4,12,0,8,10,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319441 : Forces 13 101 13 [1,6,0,4,0,12,8,10,9,11,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step226513 : Forces 13 101 12 [1,6,0,4,0,0,8,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step319438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319439⟩, True.intro⟩, step319440⟩, step319441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148698 : Forces 13 101 11 [1,6,0,4,0,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step226509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226510⟩, True.intro⟩, step226511⟩, step226512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226514 : Forces 13 101 12 [1,6,0,4,0,0,8,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step226515 : Forces 13 101 12 [1,6,11,4,0,0,8,0,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226516 : Forces 13 101 12 [1,6,0,4,11,0,8,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step226517 : Forces 13 101 12 [1,6,0,4,0,11,8,0,9,10,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step226518 : Forces 13 101 12 [1,6,0,4,0,0,8,11,9,10,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148699 : Forces 13 101 11 [1,6,0,4,0,0,8,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step226514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226515⟩, True.intro⟩, step226516⟩, step226517⟩, True.intro⟩, step226518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86984 : Forces 13 101 10 [1,6,0,4,0,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148695⟩, True.intro⟩, step148696⟩, step148697⟩, True.intro⟩, step148698⟩, True.intro⟩, step148699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148700 : Forces 13 101 11 [1,6,0,4,0,0,8,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step148701 : Forces 13 101 11 [1,6,10,4,0,0,8,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148702 : Forces 13 101 11 [1,6,0,4,10,0,8,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step226519 : Forces 13 101 12 [1,6,0,4,0,10,8,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226520 : Forces 13 101 12 [1,6,11,4,0,10,8,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step388172 : Forces 13 101 14 [1,6,0,4,11,10,8,0,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step388173 : Forces 13 101 14 [1,6,13,4,11,10,8,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step388174 : Forces 13 101 14 [1,6,0,4,11,10,8,13,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step388175 : Forces 13 101 14 [1,6,0,4,11,10,8,0,13,9,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step319442 : Forces 13 101 13 [1,6,0,4,11,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step388172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388174⟩, step388175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226521 : Forces 13 101 12 [1,6,0,4,11,10,8,0,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319442
  decide +kernel

theorem step388176 : Forces 13 101 14 [1,6,0,4,0,10,8,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388177 : Forces 13 101 14 [1,6,13,4,0,10,8,11,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441687 : Forces 13 101 16 [1,6,0,4,13,10,8,11,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441688 : Forces 13 101 16 [1,6,15,4,13,10,8,11,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441689 : Forces 13 101 16 [1,6,0,4,13,10,8,11,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step424845 : Forces 13 101 15 [1,6,0,4,13,10,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step441687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388178 : Forces 13 101 14 [1,6,0,4,13,10,8,11,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424845
  decide +kernel

theorem step441690 : Forces 13 101 16 [1,6,0,4,0,10,8,11,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441691 : Forces 13 101 16 [1,6,15,4,0,10,8,11,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441692 : Forces 13 101 16 [1,6,0,4,15,10,8,11,13,9,3,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step424846 : Forces 13 101 15 [1,6,0,4,0,10,8,11,13,9,3,2] [] Required := by
  refine splitGap ?_ step441690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441691⟩, True.intro⟩, step441692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388179 : Forces 13 101 14 [1,6,0,4,0,10,8,11,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424846
  decide +kernel

theorem step319443 : Forces 13 101 13 [1,6,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step388176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388177⟩, True.intro⟩, step388178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226522 : Forces 13 101 12 [1,6,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319443
  decide +kernel

theorem step388180 : Forces 13 101 14 [1,6,0,4,0,10,8,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388181 : Forces 13 101 14 [1,6,13,4,0,10,8,0,11,9,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step388182 : Forces 13 101 14 [1,6,0,4,13,10,8,0,11,9,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step441693 : Forces 13 101 16 [1,6,0,4,0,10,8,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441694 : Forces 13 101 16 [1,6,15,4,0,10,8,13,11,9,3,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step441695 : Forces 13 101 16 [1,6,0,4,15,10,8,13,11,9,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step424847 : Forces 13 101 15 [1,6,0,4,0,10,8,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step441693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441694⟩, True.intro⟩, step441695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388183 : Forces 13 101 14 [1,6,0,4,0,10,8,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424847
  decide +kernel

theorem step319444 : Forces 13 101 13 [1,6,0,4,0,10,8,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step388180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388181⟩, True.intro⟩, step388182⟩, True.intro⟩, True.intro⟩, step388183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226523 : Forces 13 101 12 [1,6,0,4,0,10,8,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319444
  decide +kernel

theorem step148703 : Forces 13 101 11 [1,6,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step226519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226520⟩, True.intro⟩, step226521⟩, True.intro⟩, True.intro⟩, step226522⟩, step226523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226524 : Forces 13 101 12 [1,6,0,4,0,0,8,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step226525 : Forces 13 101 12 [1,6,11,4,0,0,8,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step388184 : Forces 13 101 14 [1,6,0,4,11,0,8,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388185 : Forces 13 101 14 [1,6,13,4,11,0,8,10,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281e318a),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step448429 : Forces 13 101 17 [1,6,0,4,11,13,8,10,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448430 : Forces 13 101 17 [1,6,16,4,11,13,8,10,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step448431 : Forces 13 101 17 [1,6,0,4,11,13,8,10,16,9,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step441696 : Forces 13 101 16 [1,6,0,4,11,13,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step448429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424848 : Forces 13 101 15 [1,6,0,4,11,13,8,10,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441696
  decide +kernel

theorem step388186 : Forces 13 101 14 [1,6,0,4,11,13,8,10,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424848
  decide +kernel

theorem step448432 : Forces 13 101 17 [1,6,0,4,11,0,8,10,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448433 : Forces 13 101 17 [1,6,16,4,11,0,8,10,13,9,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step448434 : Forces 13 101 17 [1,6,0,4,11,16,8,10,13,9,3,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step441697 : Forces 13 101 16 [1,6,0,4,11,0,8,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step448432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448433⟩, True.intro⟩, True.intro⟩, step448434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424849 : Forces 13 101 15 [1,6,0,4,11,0,8,10,13,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441697
  decide +kernel

theorem step388187 : Forces 13 101 14 [1,6,0,4,11,0,8,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424849
  decide +kernel

theorem step319445 : Forces 13 101 13 [1,6,0,4,11,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388185⟩, True.intro⟩, True.intro⟩, step388186⟩, True.intro⟩, True.intro⟩, step388187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226526 : Forces 13 101 12 [1,6,0,4,11,0,8,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319445
  decide +kernel

theorem step388188 : Forces 13 101 14 [1,6,0,4,0,11,8,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388189 : Forces 13 101 14 [1,6,13,4,0,11,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441698 : Forces 13 101 16 [1,6,0,4,13,11,8,10,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441699 : Forces 13 101 16 [1,6,15,4,13,11,8,10,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441700 : Forces 13 101 16 [1,6,0,4,13,11,8,10,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step424850 : Forces 13 101 15 [1,6,0,4,13,11,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step441698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388190 : Forces 13 101 14 [1,6,0,4,13,11,8,10,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424850
  decide +kernel

theorem step441701 : Forces 13 101 16 [1,6,0,4,0,11,8,10,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441702 : Forces 13 101 16 [1,6,15,4,0,11,8,10,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441703 : Forces 13 101 16 [1,6,0,4,15,11,8,10,13,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step424851 : Forces 13 101 15 [1,6,0,4,0,11,8,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step441701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441702⟩, True.intro⟩, step441703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388191 : Forces 13 101 14 [1,6,0,4,0,11,8,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424851
  decide +kernel

theorem step319446 : Forces 13 101 13 [1,6,0,4,0,11,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388189⟩, True.intro⟩, step388190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226527 : Forces 13 101 12 [1,6,0,4,0,11,8,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319446
  decide +kernel

theorem step388192 : Forces 13 101 14 [1,6,0,4,0,0,8,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step388193 : Forces 13 101 14 [1,6,13,4,0,0,8,10,11,9,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step441704 : Forces 13 101 16 [1,6,0,4,13,0,8,10,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441705 : Forces 13 101 16 [1,6,15,4,13,0,8,10,11,9,3,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step441706 : Forces 13 101 16 [1,6,0,4,13,15,8,10,11,9,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step424852 : Forces 13 101 15 [1,6,0,4,13,0,8,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step441704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441705⟩, True.intro⟩, True.intro⟩, step441706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388194 : Forces 13 101 14 [1,6,0,4,13,0,8,10,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424852
  decide +kernel

theorem step388195 : Forces 13 101 14 [1,6,0,4,0,13,8,10,11,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step319447 : Forces 13 101 13 [1,6,0,4,0,0,8,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step388192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388193⟩, True.intro⟩, step388194⟩, step388195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226528 : Forces 13 101 12 [1,6,0,4,0,0,8,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319447
  decide +kernel

theorem step148704 : Forces 13 101 11 [1,6,0,4,0,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step226524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226525⟩, True.intro⟩, step226526⟩, step226527⟩, True.intro⟩, True.intro⟩, step226528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226529 : Forces 13 101 12 [1,6,0,4,0,0,8,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step226530 : Forces 13 101 12 [1,6,11,4,0,0,8,0,10,9,3,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step388196 : Forces 13 101 14 [1,6,0,4,11,0,8,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388197 : Forces 13 101 14 [1,6,13,4,11,0,8,0,10,9,3,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step388198 : Forces 13 101 14 [1,6,0,4,11,13,8,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step448435 : Forces 13 101 17 [1,6,0,4,11,0,8,13,10,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448436 : Forces 13 101 17 [1,6,16,4,11,0,8,13,10,9,3,2] [] Required := by
  refine collision 1 3 8 11 22 ?_
  decide +kernel

theorem step448437 : Forces 13 101 17 [1,6,0,4,11,16,8,13,10,9,3,2] [] Required := by
  refine collision 5 7 8 12 24 ?_
  decide +kernel

theorem step441707 : Forces 13 101 16 [1,6,0,4,11,0,8,13,10,9,3,2] [] Required := by
  refine splitGap ?_ step448435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448436⟩, True.intro⟩, True.intro⟩, step448437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424853 : Forces 13 101 15 [1,6,0,4,11,0,8,13,10,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441707
  decide +kernel

theorem step388199 : Forces 13 101 14 [1,6,0,4,11,0,8,13,10,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424853
  decide +kernel

theorem step319448 : Forces 13 101 13 [1,6,0,4,11,0,8,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step388196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388197⟩, True.intro⟩, True.intro⟩, step388198⟩, True.intro⟩, step388199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226531 : Forces 13 101 12 [1,6,0,4,11,0,8,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319448
  decide +kernel

theorem step226532 : Forces 13 101 12 [1,6,0,4,0,11,8,0,10,9,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step226533 : Forces 13 101 12 [1,6,0,4,0,0,8,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148705 : Forces 13 101 11 [1,6,0,4,0,0,8,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step226529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226530⟩, True.intro⟩, step226531⟩, step226532⟩, True.intro⟩, step226533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86985 : Forces 13 101 10 [1,6,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148701⟩, True.intro⟩, step148702⟩, step148703⟩, True.intro⟩, step148704⟩, step148705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86986 : Forces 13 101 10 [1,6,0,4,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step86987 : Forces 13 101 10 [1,6,9,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step148706 : Forces 13 101 11 [1,6,0,4,9,0,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step148707 : Forces 13 101 11 [1,6,10,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step226534 : Forces 13 101 12 [1,6,0,4,9,10,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226535 : Forces 13 101 12 [1,6,11,4,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step226536 : Forces 13 101 12 [1,6,0,4,9,10,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step226537 : Forces 13 101 12 [1,6,0,4,9,10,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step319449 : Forces 13 101 13 [1,6,0,4,9,10,0,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step319450 : Forces 13 101 13 [1,6,12,4,9,10,0,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441708 : Forces 13 101 16 [1,6,0,4,9,10,12,8,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441709 : Forces 13 101 16 [1,6,15,4,9,10,12,8,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step441710 : Forces 13 101 16 [1,6,0,4,9,10,12,8,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step424854 : Forces 13 101 15 [1,6,0,4,9,10,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step441708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388200 : Forces 13 101 14 [1,6,0,4,9,10,12,8,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424854
  decide +kernel

theorem step319451 : Forces 13 101 13 [1,6,0,4,9,10,12,8,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388200
  decide +kernel

theorem step319452 : Forces 13 101 13 [1,6,0,4,9,10,0,8,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step226538 : Forces 13 101 12 [1,6,0,4,9,10,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step319449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319451⟩, True.intro⟩, step319452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148708 : Forces 13 101 11 [1,6,0,4,9,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226536⟩, True.intro⟩, step226537⟩, step226538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226539 : Forces 13 101 12 [1,6,0,4,9,0,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226540 : Forces 13 101 12 [1,6,11,4,9,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step319453 : Forces 13 101 13 [1,6,0,4,9,11,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319454 : Forces 13 101 13 [1,6,12,4,9,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step319455 : Forces 13 101 13 [1,6,0,4,9,11,10,8,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step424855 : Forces 13 101 15 [1,6,0,4,9,11,10,8,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424856 : Forces 13 101 15 [1,6,14,4,9,11,10,8,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424857 : Forces 13 101 15 [1,6,0,4,9,11,10,8,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step388201 : Forces 13 101 14 [1,6,0,4,9,11,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step424855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319456 : Forces 13 101 13 [1,6,0,4,9,11,10,8,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388201
  decide +kernel

theorem step226541 : Forces 13 101 12 [1,6,0,4,9,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step319453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319455⟩, step319456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319457 : Forces 13 101 13 [1,6,0,4,9,0,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319458 : Forces 13 101 13 [1,6,12,4,9,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step424858 : Forces 13 101 15 [1,6,0,4,9,12,10,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424859 : Forces 13 101 15 [1,6,14,4,9,12,10,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424860 : Forces 13 101 15 [1,6,0,4,9,12,10,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388202 : Forces 13 101 14 [1,6,0,4,9,12,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step424858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319459 : Forces 13 101 13 [1,6,0,4,9,12,10,8,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388202
  decide +kernel

theorem step424861 : Forces 13 101 15 [1,6,0,4,9,0,10,8,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424862 : Forces 13 101 15 [1,6,14,4,9,0,10,8,11,12,3,2] [] Required := by
  refine collision 0 5 7 11 34 ?_
  decide +kernel

theorem step424863 : Forces 13 101 15 [1,6,0,4,9,14,10,8,11,12,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step388203 : Forces 13 101 14 [1,6,0,4,9,0,10,8,11,12,3,2] [] Required := by
  refine splitGap ?_ step424861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424862⟩, True.intro⟩, True.intro⟩, step424863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319460 : Forces 13 101 13 [1,6,0,4,9,0,10,8,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388203
  decide +kernel

theorem step226542 : Forces 13 101 12 [1,6,0,4,9,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step319457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319458⟩, True.intro⟩, True.intro⟩, step319459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319461 : Forces 13 101 13 [1,6,0,4,9,0,10,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319462 : Forces 13 101 13 [1,6,12,4,9,0,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441711 : Forces 13 101 16 [1,6,0,4,9,12,10,8,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441712 : Forces 13 101 16 [1,6,15,4,9,12,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step441713 : Forces 13 101 16 [1,6,0,4,9,12,10,8,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step424864 : Forces 13 101 15 [1,6,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step441711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388204 : Forces 13 101 14 [1,6,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424864
  decide +kernel

theorem step319463 : Forces 13 101 13 [1,6,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388204
  decide +kernel

theorem step441714 : Forces 13 101 16 [1,6,0,4,9,0,10,8,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441715 : Forces 13 101 16 [1,6,15,4,9,0,10,8,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441716 : Forces 13 101 16 [1,6,0,4,9,15,10,8,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424865 : Forces 13 101 15 [1,6,0,4,9,0,10,8,12,11,3,2] [] Required := by
  refine splitGap ?_ step441714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441715⟩, True.intro⟩, True.intro⟩, step441716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388205 : Forces 13 101 14 [1,6,0,4,9,0,10,8,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424865
  decide +kernel

theorem step319464 : Forces 13 101 13 [1,6,0,4,9,0,10,8,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388205
  decide +kernel

theorem step226543 : Forces 13 101 12 [1,6,0,4,9,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step319461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319462⟩, True.intro⟩, True.intro⟩, step319463⟩, True.intro⟩, True.intro⟩, step319464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148709 : Forces 13 101 11 [1,6,0,4,9,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226540⟩, True.intro⟩, True.intro⟩, step226541⟩, True.intro⟩, True.intro⟩, step226542⟩, step226543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226544 : Forces 13 101 12 [1,6,0,4,9,0,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226545 : Forces 13 101 12 [1,6,11,4,9,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319465 : Forces 13 101 13 [1,6,0,4,9,11,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319466 : Forces 13 101 13 [1,6,12,4,9,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319467 : Forces 13 101 13 [1,6,0,4,9,11,12,8,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424866 : Forces 13 101 15 [1,6,0,4,9,11,0,8,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step424867 : Forces 13 101 15 [1,6,14,4,9,11,0,8,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step424868 : Forces 13 101 15 [1,6,0,4,9,11,14,8,10,12,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step388206 : Forces 13 101 14 [1,6,0,4,9,11,0,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step424866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319468 : Forces 13 101 13 [1,6,0,4,9,11,0,8,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388206
  decide +kernel

theorem step226546 : Forces 13 101 12 [1,6,0,4,9,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319467⟩, True.intro⟩, True.intro⟩, step319468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319469 : Forces 13 101 13 [1,6,0,4,9,0,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319470 : Forces 13 101 13 [1,6,12,4,9,0,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step424869 : Forces 13 101 15 [1,6,0,4,9,12,11,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424870 : Forces 13 101 15 [1,6,14,4,9,12,11,8,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step424871 : Forces 13 101 15 [1,6,0,4,9,12,11,8,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388207 : Forces 13 101 14 [1,6,0,4,9,12,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step424869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319471 : Forces 13 101 13 [1,6,0,4,9,12,11,8,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388207
  decide +kernel

theorem step424872 : Forces 13 101 15 [1,6,0,4,9,0,11,8,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424873 : Forces 13 101 15 [1,6,14,4,9,0,11,8,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step424874 : Forces 13 101 15 [1,6,0,4,9,14,11,8,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step388208 : Forces 13 101 14 [1,6,0,4,9,0,11,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step424872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424873⟩, True.intro⟩, True.intro⟩, step424874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319472 : Forces 13 101 13 [1,6,0,4,9,0,11,8,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388208
  decide +kernel

theorem step226547 : Forces 13 101 12 [1,6,0,4,9,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319470⟩, True.intro⟩, True.intro⟩, step319471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319473 : Forces 13 101 13 [1,6,0,4,9,0,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step319474 : Forces 13 101 13 [1,6,12,4,9,0,0,8,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319475 : Forces 13 101 13 [1,6,0,4,9,12,0,8,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step441717 : Forces 13 101 16 [1,6,0,4,9,0,12,8,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441718 : Forces 13 101 16 [1,6,15,4,9,0,12,8,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step441719 : Forces 13 101 16 [1,6,0,4,9,15,12,8,10,11,3,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step424875 : Forces 13 101 15 [1,6,0,4,9,0,12,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step441717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441718⟩, True.intro⟩, True.intro⟩, step441719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388209 : Forces 13 101 14 [1,6,0,4,9,0,12,8,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424875
  decide +kernel

theorem step319476 : Forces 13 101 13 [1,6,0,4,9,0,12,8,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388209
  decide +kernel

theorem step226548 : Forces 13 101 12 [1,6,0,4,9,0,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step319473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319474⟩, True.intro⟩, True.intro⟩, step319475⟩, step319476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148710 : Forces 13 101 11 [1,6,0,4,9,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step226544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226545⟩, True.intro⟩, True.intro⟩, step226546⟩, step226547⟩, True.intro⟩, True.intro⟩, step226548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148711 : Forces 13 101 11 [1,6,0,4,9,0,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step86988 : Forces 13 101 10 [1,6,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148707⟩, True.intro⟩, True.intro⟩, step148708⟩, step148709⟩, True.intro⟩, step148710⟩, step148711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148712 : Forces 13 101 11 [1,6,0,4,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step148713 : Forces 13 101 11 [1,6,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step226549 : Forces 13 101 12 [1,6,0,4,10,9,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226550 : Forces 13 101 12 [1,6,11,4,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step226551 : Forces 13 101 12 [1,6,0,4,10,9,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step226552 : Forces 13 101 12 [1,6,0,4,10,9,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step226553 : Forces 13 101 12 [1,6,0,4,10,9,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148714 : Forces 13 101 11 [1,6,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226551⟩, True.intro⟩, step226552⟩, step226553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226554 : Forces 13 101 12 [1,6,0,4,0,9,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226555 : Forces 13 101 12 [1,6,11,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step319477 : Forces 13 101 13 [1,6,0,4,11,9,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319478 : Forces 13 101 13 [1,6,12,4,11,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step319479 : Forces 13 101 13 [1,6,0,4,11,9,10,8,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319480 : Forces 13 101 13 [1,6,0,4,11,9,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226556 : Forces 13 101 12 [1,6,0,4,11,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step319477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319479⟩, step319480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226557 : Forces 13 101 12 [1,6,0,4,0,9,10,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319481 : Forces 13 101 13 [1,6,0,4,0,9,10,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319482 : Forces 13 101 13 [1,6,12,4,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319483 : Forces 13 101 13 [1,6,0,4,12,9,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388210 : Forces 13 101 14 [1,6,0,4,0,9,10,8,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388211 : Forces 13 101 14 [1,6,13,4,0,9,10,8,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388212 : Forces 13 101 14 [1,6,0,4,13,9,10,8,12,11,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step319484 : Forces 13 101 13 [1,6,0,4,0,9,10,8,12,11,3,2] [] Required := by
  refine splitGap ?_ step388210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388211⟩, True.intro⟩, step388212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226558 : Forces 13 101 12 [1,6,0,4,0,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step319481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319482⟩, True.intro⟩, step319483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148715 : Forces 13 101 11 [1,6,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226555⟩, True.intro⟩, step226556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226557⟩, step226558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226559 : Forces 13 101 12 [1,6,0,4,0,9,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226560 : Forces 13 101 12 [1,6,11,4,0,9,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319485 : Forces 13 101 13 [1,6,0,4,11,9,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319486 : Forces 13 101 13 [1,6,12,4,11,9,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319487 : Forces 13 101 13 [1,6,0,4,11,9,12,8,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step319488 : Forces 13 101 13 [1,6,0,4,11,9,0,8,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226561 : Forces 13 101 12 [1,6,0,4,11,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319487⟩, True.intro⟩, True.intro⟩, step319488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319489 : Forces 13 101 13 [1,6,0,4,0,9,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319490 : Forces 13 101 13 [1,6,12,4,0,9,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step388213 : Forces 13 101 14 [1,6,0,4,12,9,11,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388214 : Forces 13 101 14 [1,6,13,4,12,9,11,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step388215 : Forces 13 101 14 [1,6,0,4,12,9,11,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step319491 : Forces 13 101 13 [1,6,0,4,12,9,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step388213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388216 : Forces 13 101 14 [1,6,0,4,0,9,11,8,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388217 : Forces 13 101 14 [1,6,13,4,0,9,11,8,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388218 : Forces 13 101 14 [1,6,0,4,13,9,11,8,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step319492 : Forces 13 101 13 [1,6,0,4,0,9,11,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step388216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388217⟩, True.intro⟩, step388218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226562 : Forces 13 101 12 [1,6,0,4,0,9,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319490⟩, True.intro⟩, step319491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319493 : Forces 13 101 13 [1,6,0,4,0,9,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319494 : Forces 13 101 13 [1,6,12,4,0,9,0,8,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319495 : Forces 13 101 13 [1,6,0,4,12,9,0,8,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319496 : Forces 13 101 13 [1,6,0,4,0,9,12,8,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step226563 : Forces 13 101 12 [1,6,0,4,0,9,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step319493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319494⟩, True.intro⟩, step319495⟩, True.intro⟩, step319496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148716 : Forces 13 101 11 [1,6,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step226559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226560⟩, True.intro⟩, step226561⟩, True.intro⟩, step226562⟩, True.intro⟩, True.intro⟩, step226563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226564 : Forces 13 101 12 [1,6,0,4,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226565 : Forces 13 101 12 [1,6,11,4,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226566 : Forces 13 101 12 [1,6,0,4,11,9,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319497 : Forces 13 101 13 [1,6,0,4,0,9,11,8,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319498 : Forces 13 101 13 [1,6,12,4,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424876 : Forces 13 101 15 [1,6,0,4,12,9,11,8,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424877 : Forces 13 101 15 [1,6,14,4,12,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step424878 : Forces 13 101 15 [1,6,0,4,12,9,11,8,14,10,3,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step388219 : Forces 13 101 14 [1,6,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step424876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319499 : Forces 13 101 13 [1,6,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388219
  decide +kernel

theorem step319500 : Forces 13 101 13 [1,6,0,4,0,9,11,8,12,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step226567 : Forces 13 101 12 [1,6,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step319497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319498⟩, True.intro⟩, step319499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319501 : Forces 13 101 13 [1,6,0,4,0,9,0,8,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319502 : Forces 13 101 13 [1,6,12,4,0,9,0,8,11,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319503 : Forces 13 101 13 [1,6,0,4,12,9,0,8,11,10,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step319504 : Forces 13 101 13 [1,6,0,4,0,9,12,8,11,10,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step226568 : Forces 13 101 12 [1,6,0,4,0,9,0,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step319501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319502⟩, True.intro⟩, step319503⟩, True.intro⟩, step319504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148717 : Forces 13 101 11 [1,6,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step226564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226565⟩, True.intro⟩, step226566⟩, True.intro⟩, step226567⟩, True.intro⟩, step226568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86989 : Forces 13 101 10 [1,6,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148713⟩, True.intro⟩, step148714⟩, True.intro⟩, step148715⟩, True.intro⟩, step148716⟩, step148717⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
