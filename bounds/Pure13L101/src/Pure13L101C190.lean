import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24587 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step24588 : Forces 13 101 9 [1,2,8,7,0,0,6,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step106551 : Forces 13 101 11 [1,2,0,7,8,0,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106552 : Forces 13 101 11 [1,2,10,7,8,0,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step172439 : Forces 13 101 12 [1,2,0,7,8,10,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172440 : Forces 13 101 12 [1,2,11,7,8,10,6,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step260383 : Forces 13 101 13 [1,2,0,7,8,10,6,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260384 : Forces 13 101 13 [1,2,12,7,8,10,6,11,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step352130 : Forces 13 101 14 [1,2,0,7,8,10,6,11,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352131 : Forces 13 101 14 [1,2,13,7,8,10,6,11,12,0,5,4] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step352132 : Forces 13 101 14 [1,2,0,7,8,10,6,11,12,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step260385 : Forces 13 101 13 [1,2,0,7,8,10,6,11,12,0,5,4] [] Required := by
  refine splitGap ?_ step352130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260386 : Forces 13 101 13 [1,2,0,7,8,10,6,11,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172441 : Forces 13 101 12 [1,2,0,7,8,10,6,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step260383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260385⟩, step260386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260387 : Forces 13 101 13 [1,2,0,7,8,10,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260388 : Forces 13 101 13 [1,2,12,7,8,10,6,0,11,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260389 : Forces 13 101 13 [1,2,0,7,8,10,6,12,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step352133 : Forces 13 101 14 [1,2,0,7,8,10,6,0,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352134 : Forces 13 101 14 [1,2,13,7,8,10,6,0,11,12,5,4] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step352135 : Forces 13 101 14 [1,2,0,7,8,10,6,13,11,12,5,4] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step260390 : Forces 13 101 13 [1,2,0,7,8,10,6,0,11,12,5,4] [] Required := by
  refine splitGap ?_ step352133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172442 : Forces 13 101 12 [1,2,0,7,8,10,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260389⟩, True.intro⟩, step260390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172443 : Forces 13 101 12 [1,2,0,7,8,10,6,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106553 : Forces 13 101 11 [1,2,0,7,8,10,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172441⟩, step172442⟩, step172443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172444 : Forces 13 101 12 [1,2,0,7,8,0,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172445 : Forces 13 101 12 [1,2,11,7,8,0,6,10,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step260391 : Forces 13 101 13 [1,2,0,7,8,11,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260392 : Forces 13 101 13 [1,2,12,7,8,11,6,10,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step352136 : Forces 13 101 14 [1,2,0,7,8,11,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352137 : Forces 13 101 14 [1,2,13,7,8,11,6,10,12,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step352138 : Forces 13 101 14 [1,2,0,7,8,11,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step260393 : Forces 13 101 13 [1,2,0,7,8,11,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step352136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260394 : Forces 13 101 13 [1,2,0,7,8,11,6,10,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172446 : Forces 13 101 12 [1,2,0,7,8,11,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260393⟩, step260394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260395 : Forces 13 101 13 [1,2,0,7,8,0,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260396 : Forces 13 101 13 [1,2,12,7,8,0,6,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step260397 : Forces 13 101 13 [1,2,0,7,8,12,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260398 : Forces 13 101 13 [1,2,0,7,8,0,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172447 : Forces 13 101 12 [1,2,0,7,8,0,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step260395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260396⟩, True.intro⟩, True.intro⟩, step260397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172448 : Forces 13 101 12 [1,2,0,7,8,0,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106554 : Forces 13 101 11 [1,2,0,7,8,0,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172445⟩, True.intro⟩, True.intro⟩, step172446⟩, True.intro⟩, True.intro⟩, step172447⟩, step172448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172449 : Forces 13 101 12 [1,2,0,7,8,0,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172450 : Forces 13 101 12 [1,2,11,7,8,0,6,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step260399 : Forces 13 101 13 [1,2,0,7,8,11,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260400 : Forces 13 101 13 [1,2,12,7,8,11,6,0,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step352139 : Forces 13 101 14 [1,2,0,7,8,11,6,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352140 : Forces 13 101 14 [1,2,13,7,8,11,6,12,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step352141 : Forces 13 101 14 [1,2,0,7,8,11,6,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step260401 : Forces 13 101 13 [1,2,0,7,8,11,6,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step352139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260402 : Forces 13 101 13 [1,2,0,7,8,11,6,0,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172451 : Forces 13 101 12 [1,2,0,7,8,11,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260401⟩, True.intro⟩, step260402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260403 : Forces 13 101 13 [1,2,0,7,8,0,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260404 : Forces 13 101 13 [1,2,12,7,8,0,6,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step260405 : Forces 13 101 13 [1,2,0,7,8,12,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260406 : Forces 13 101 13 [1,2,0,7,8,0,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172452 : Forces 13 101 12 [1,2,0,7,8,0,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step260403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260404⟩, True.intro⟩, True.intro⟩, step260405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260407 : Forces 13 101 13 [1,2,0,7,8,0,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step260408 : Forces 13 101 13 [1,2,12,7,8,0,6,0,10,11,5,4] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step260409 : Forces 13 101 13 [1,2,0,7,8,12,6,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step352142 : Forces 13 101 14 [1,2,0,7,8,0,6,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step352143 : Forces 13 101 14 [1,2,13,7,8,0,6,12,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352144 : Forces 13 101 14 [1,2,0,7,8,13,6,12,10,11,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step260410 : Forces 13 101 13 [1,2,0,7,8,0,6,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step352142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352143⟩, True.intro⟩, True.intro⟩, step352144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172453 : Forces 13 101 12 [1,2,0,7,8,0,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step260407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260408⟩, True.intro⟩, True.intro⟩, step260409⟩, True.intro⟩, step260410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106555 : Forces 13 101 11 [1,2,0,7,8,0,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172450⟩, True.intro⟩, True.intro⟩, step172451⟩, True.intro⟩, step172452⟩, True.intro⟩, step172453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106556 : Forces 13 101 11 [1,2,0,7,8,0,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55009 : Forces 13 101 10 [1,2,0,7,8,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106552⟩, True.intro⟩, True.intro⟩, step106553⟩, True.intro⟩, step106554⟩, step106555⟩, step106556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24589 : Forces 13 101 9 [1,2,0,7,8,0,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55009
  decide +kernel

theorem step106557 : Forces 13 101 11 [1,2,0,7,0,8,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106558 : Forces 13 101 11 [1,2,10,7,0,8,6,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step172454 : Forces 13 101 12 [1,2,0,7,10,8,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172455 : Forces 13 101 12 [1,2,11,7,10,8,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step172456 : Forces 13 101 12 [1,2,0,7,10,8,6,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step260411 : Forces 13 101 13 [1,2,0,7,10,8,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260412 : Forces 13 101 13 [1,2,12,7,10,8,6,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260413 : Forces 13 101 13 [1,2,0,7,10,8,6,12,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260414 : Forces 13 101 13 [1,2,0,7,10,8,6,0,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172457 : Forces 13 101 12 [1,2,0,7,10,8,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260413⟩, True.intro⟩, step260414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260415 : Forces 13 101 13 [1,2,0,7,10,8,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260416 : Forces 13 101 13 [1,2,12,7,10,8,6,0,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260417 : Forces 13 101 13 [1,2,0,7,10,8,6,12,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step352145 : Forces 13 101 14 [1,2,0,7,10,8,6,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352146 : Forces 13 101 14 [1,2,13,7,10,8,6,0,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352147 : Forces 13 101 14 [1,2,0,7,10,8,6,13,12,11,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step260418 : Forces 13 101 13 [1,2,0,7,10,8,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step352145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172458 : Forces 13 101 12 [1,2,0,7,10,8,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260417⟩, step260418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106559 : Forces 13 101 11 [1,2,0,7,10,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172456⟩, step172457⟩, step172458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172459 : Forces 13 101 12 [1,2,0,7,0,8,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172460 : Forces 13 101 12 [1,2,11,7,0,8,6,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260419 : Forces 13 101 13 [1,2,0,7,11,8,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260420 : Forces 13 101 13 [1,2,12,7,11,8,6,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step352148 : Forces 13 101 14 [1,2,0,7,11,8,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352149 : Forces 13 101 14 [1,2,13,7,11,8,6,10,12,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step352150 : Forces 13 101 14 [1,2,0,7,11,8,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step260421 : Forces 13 101 13 [1,2,0,7,11,8,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step352148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352151 : Forces 13 101 14 [1,2,0,7,11,8,6,10,0,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352152 : Forces 13 101 14 [1,2,13,7,11,8,6,10,0,12,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352153 : Forces 13 101 14 [1,2,0,7,11,8,6,10,13,12,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step260422 : Forces 13 101 13 [1,2,0,7,11,8,6,10,0,12,5,4] [] Required := by
  refine splitGap ?_ step352151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172461 : Forces 13 101 12 [1,2,0,7,11,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step260419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260421⟩, step260422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260423 : Forces 13 101 13 [1,2,0,7,0,8,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260424 : Forces 13 101 13 [1,2,12,7,0,8,6,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step260425 : Forces 13 101 13 [1,2,0,7,12,8,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260426 : Forces 13 101 13 [1,2,0,7,0,8,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172462 : Forces 13 101 12 [1,2,0,7,0,8,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step260423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260424⟩, True.intro⟩, step260425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172463 : Forces 13 101 12 [1,2,0,7,0,8,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106560 : Forces 13 101 11 [1,2,0,7,0,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172460⟩, True.intro⟩, step172461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172462⟩, step172463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172464 : Forces 13 101 12 [1,2,0,7,0,8,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172465 : Forces 13 101 12 [1,2,11,7,0,8,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260427 : Forces 13 101 13 [1,2,0,7,11,8,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260428 : Forces 13 101 13 [1,2,12,7,11,8,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260429 : Forces 13 101 13 [1,2,0,7,11,8,6,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step352154 : Forces 13 101 14 [1,2,0,7,11,8,6,0,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352155 : Forces 13 101 14 [1,2,13,7,11,8,6,0,10,12,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step352156 : Forces 13 101 14 [1,2,0,7,11,8,6,13,10,12,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step260430 : Forces 13 101 13 [1,2,0,7,11,8,6,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step352154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172466 : Forces 13 101 12 [1,2,0,7,11,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260429⟩, True.intro⟩, step260430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260431 : Forces 13 101 13 [1,2,0,7,0,8,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260432 : Forces 13 101 13 [1,2,12,7,0,8,6,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step260433 : Forces 13 101 13 [1,2,0,7,12,8,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260434 : Forces 13 101 13 [1,2,0,7,0,8,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172467 : Forces 13 101 12 [1,2,0,7,0,8,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step260431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260432⟩, True.intro⟩, step260433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260435 : Forces 13 101 13 [1,2,0,7,0,8,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260436 : Forces 13 101 13 [1,2,12,7,0,8,6,0,10,11,5,4] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step260437 : Forces 13 101 13 [1,2,0,7,12,8,6,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step260438 : Forces 13 101 13 [1,2,0,7,0,8,6,12,10,11,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step172468 : Forces 13 101 12 [1,2,0,7,0,8,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step260435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260436⟩, True.intro⟩, step260437⟩, True.intro⟩, True.intro⟩, step260438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106561 : Forces 13 101 11 [1,2,0,7,0,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172465⟩, True.intro⟩, step172466⟩, True.intro⟩, True.intro⟩, step172467⟩, True.intro⟩, step172468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172469 : Forces 13 101 12 [1,2,0,7,0,8,6,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172470 : Forces 13 101 12 [1,2,11,7,0,8,6,0,0,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step172471 : Forces 13 101 12 [1,2,0,7,11,8,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step260439 : Forces 13 101 13 [1,2,0,7,0,8,6,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260440 : Forces 13 101 13 [1,2,12,7,0,8,6,11,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260441 : Forces 13 101 13 [1,2,0,7,12,8,6,11,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step352157 : Forces 13 101 14 [1,2,0,7,0,8,6,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352158 : Forces 13 101 14 [1,2,13,7,0,8,6,11,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352159 : Forces 13 101 14 [1,2,0,7,13,8,6,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step260442 : Forces 13 101 13 [1,2,0,7,0,8,6,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step352157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352158⟩, True.intro⟩, step352159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172472 : Forces 13 101 12 [1,2,0,7,0,8,6,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step260439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260440⟩, True.intro⟩, step260441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260443 : Forces 13 101 13 [1,2,0,7,0,8,6,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260444 : Forces 13 101 13 [1,2,12,7,0,8,6,0,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260445 : Forces 13 101 13 [1,2,0,7,12,8,6,0,11,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260446 : Forces 13 101 13 [1,2,0,7,0,8,6,12,11,10,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step172473 : Forces 13 101 12 [1,2,0,7,0,8,6,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step260443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260444⟩, True.intro⟩, step260445⟩, True.intro⟩, True.intro⟩, step260446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106562 : Forces 13 101 11 [1,2,0,7,0,8,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step172469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172470⟩, True.intro⟩, step172471⟩, True.intro⟩, True.intro⟩, step172472⟩, step172473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55010 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106558⟩, True.intro⟩, step106559⟩, True.intro⟩, True.intro⟩, step106560⟩, step106561⟩, step106562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24590 : Forces 13 101 9 [1,2,0,7,0,8,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55010
  decide +kernel

theorem step106563 : Forces 13 101 11 [1,2,0,7,0,0,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106564 : Forces 13 101 11 [1,2,10,7,0,0,6,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step172474 : Forces 13 101 12 [1,2,0,7,10,0,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172475 : Forces 13 101 12 [1,2,11,7,10,0,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172476 : Forces 13 101 12 [1,2,0,7,10,11,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step260447 : Forces 13 101 13 [1,2,0,7,10,0,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260448 : Forces 13 101 13 [1,2,12,7,10,0,6,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step352160 : Forces 13 101 14 [1,2,0,7,10,12,6,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352161 : Forces 13 101 14 [1,2,13,7,10,12,6,8,11,0,5,4] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step352162 : Forces 13 101 14 [1,2,0,7,10,12,6,8,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step260449 : Forces 13 101 13 [1,2,0,7,10,12,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step352160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260450 : Forces 13 101 13 [1,2,0,7,10,0,6,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172477 : Forces 13 101 12 [1,2,0,7,10,0,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260448⟩, True.intro⟩, True.intro⟩, step260449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260451 : Forces 13 101 13 [1,2,0,7,10,0,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260452 : Forces 13 101 13 [1,2,12,7,10,0,6,8,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352163 : Forces 13 101 14 [1,2,0,7,10,12,6,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352164 : Forces 13 101 14 [1,2,13,7,10,12,6,8,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352165 : Forces 13 101 14 [1,2,0,7,10,12,6,8,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step260453 : Forces 13 101 13 [1,2,0,7,10,12,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step352163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260454 : Forces 13 101 13 [1,2,0,7,10,0,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172478 : Forces 13 101 12 [1,2,0,7,10,0,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step260451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260452⟩, True.intro⟩, True.intro⟩, step260453⟩, True.intro⟩, True.intro⟩, step260454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106565 : Forces 13 101 11 [1,2,0,7,10,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172475⟩, True.intro⟩, True.intro⟩, step172476⟩, True.intro⟩, True.intro⟩, step172477⟩, step172478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172479 : Forces 13 101 12 [1,2,0,7,0,10,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172480 : Forces 13 101 12 [1,2,11,7,0,10,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260455 : Forces 13 101 13 [1,2,0,7,11,10,6,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260456 : Forces 13 101 13 [1,2,12,7,11,10,6,8,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352166 : Forces 13 101 14 [1,2,0,7,11,10,6,8,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352167 : Forces 13 101 14 [1,2,13,7,11,10,6,8,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step352168 : Forces 13 101 14 [1,2,0,7,11,10,6,8,12,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step260457 : Forces 13 101 13 [1,2,0,7,11,10,6,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step352166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260458 : Forces 13 101 13 [1,2,0,7,11,10,6,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172481 : Forces 13 101 12 [1,2,0,7,11,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step260455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260457⟩, step260458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260459 : Forces 13 101 13 [1,2,0,7,0,10,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260460 : Forces 13 101 13 [1,2,12,7,0,10,6,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step260461 : Forces 13 101 13 [1,2,0,7,12,10,6,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step352169 : Forces 13 101 14 [1,2,0,7,0,10,6,8,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352170 : Forces 13 101 14 [1,2,13,7,0,10,6,8,11,12,5,4] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step352171 : Forces 13 101 14 [1,2,0,7,13,10,6,8,11,12,5,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step260462 : Forces 13 101 13 [1,2,0,7,0,10,6,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step352169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352170⟩, True.intro⟩, step352171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172482 : Forces 13 101 12 [1,2,0,7,0,10,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260460⟩, True.intro⟩, step260461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172483 : Forces 13 101 12 [1,2,0,7,0,10,6,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106566 : Forces 13 101 11 [1,2,0,7,0,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172480⟩, True.intro⟩, step172481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172482⟩, step172483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172484 : Forces 13 101 12 [1,2,0,7,0,0,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172485 : Forces 13 101 12 [1,2,11,7,0,0,6,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step172486 : Forces 13 101 12 [1,2,0,7,11,0,6,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260463 : Forces 13 101 13 [1,2,0,7,0,11,6,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260464 : Forces 13 101 13 [1,2,12,7,0,11,6,8,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352172 : Forces 13 101 14 [1,2,0,7,12,11,6,8,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352173 : Forces 13 101 14 [1,2,13,7,12,11,6,8,10,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352174 : Forces 13 101 14 [1,2,0,7,12,11,6,8,10,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260465 : Forces 13 101 13 [1,2,0,7,12,11,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step352172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260466 : Forces 13 101 13 [1,2,0,7,0,11,6,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172487 : Forces 13 101 12 [1,2,0,7,0,11,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step260463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260464⟩, True.intro⟩, step260465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172488 : Forces 13 101 12 [1,2,0,7,0,0,6,8,10,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106567 : Forces 13 101 11 [1,2,0,7,0,0,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172485⟩, True.intro⟩, step172486⟩, step172487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172489 : Forces 13 101 12 [1,2,0,7,0,0,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172490 : Forces 13 101 12 [1,2,11,7,0,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260467 : Forces 13 101 13 [1,2,0,7,11,0,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260468 : Forces 13 101 13 [1,2,12,7,11,0,6,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260469 : Forces 13 101 13 [1,2,0,7,11,12,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step260470 : Forces 13 101 13 [1,2,0,7,11,0,6,8,12,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172491 : Forces 13 101 12 [1,2,0,7,11,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260468⟩, True.intro⟩, True.intro⟩, step260469⟩, True.intro⟩, True.intro⟩, step260470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260471 : Forces 13 101 13 [1,2,0,7,0,11,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260472 : Forces 13 101 13 [1,2,12,7,0,11,6,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260473 : Forces 13 101 13 [1,2,0,7,12,11,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step352175 : Forces 13 101 14 [1,2,0,7,0,11,6,8,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352176 : Forces 13 101 14 [1,2,13,7,0,11,6,8,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352177 : Forces 13 101 14 [1,2,0,7,13,11,6,8,12,10,5,4] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step260474 : Forces 13 101 13 [1,2,0,7,0,11,6,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step352175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352176⟩, True.intro⟩, step352177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172492 : Forces 13 101 12 [1,2,0,7,0,11,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260472⟩, True.intro⟩, step260473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172493 : Forces 13 101 12 [1,2,0,7,0,0,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106568 : Forces 13 101 11 [1,2,0,7,0,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step172489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172490⟩, True.intro⟩, step172491⟩, step172492⟩, True.intro⟩, True.intro⟩, step172493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55011 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106564⟩, True.intro⟩, step106565⟩, step106566⟩, True.intro⟩, True.intro⟩, step106567⟩, step106568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24591 : Forces 13 101 9 [1,2,0,7,0,0,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55011
  decide +kernel

theorem step106569 : Forces 13 101 11 [1,2,0,7,0,0,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106570 : Forces 13 101 11 [1,2,10,7,0,0,6,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step172494 : Forces 13 101 12 [1,2,0,7,10,0,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172495 : Forces 13 101 12 [1,2,11,7,10,0,6,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step172496 : Forces 13 101 12 [1,2,0,7,10,11,6,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step172497 : Forces 13 101 12 [1,2,0,7,10,0,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step260475 : Forces 13 101 13 [1,2,0,7,10,0,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step260476 : Forces 13 101 13 [1,2,12,7,10,0,6,0,8,11,5,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step260477 : Forces 13 101 13 [1,2,0,7,10,12,6,0,8,11,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step260478 : Forces 13 101 13 [1,2,0,7,10,0,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172498 : Forces 13 101 12 [1,2,0,7,10,0,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260476⟩, True.intro⟩, True.intro⟩, step260477⟩, True.intro⟩, step260478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106571 : Forces 13 101 11 [1,2,0,7,10,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172495⟩, True.intro⟩, True.intro⟩, step172496⟩, True.intro⟩, step172497⟩, True.intro⟩, step172498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172499 : Forces 13 101 12 [1,2,0,7,0,10,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172500 : Forces 13 101 12 [1,2,11,7,0,10,6,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step260479 : Forces 13 101 13 [1,2,0,7,11,10,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260480 : Forces 13 101 13 [1,2,12,7,11,10,6,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step260481 : Forces 13 101 13 [1,2,0,7,11,10,6,12,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260482 : Forces 13 101 13 [1,2,0,7,11,10,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172501 : Forces 13 101 12 [1,2,0,7,11,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260481⟩, True.intro⟩, step260482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260483 : Forces 13 101 13 [1,2,0,7,0,10,6,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260484 : Forces 13 101 13 [1,2,12,7,0,10,6,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step260485 : Forces 13 101 13 [1,2,0,7,12,10,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260486 : Forces 13 101 13 [1,2,0,7,0,10,6,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172502 : Forces 13 101 12 [1,2,0,7,0,10,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260484⟩, True.intro⟩, step260485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172503 : Forces 13 101 12 [1,2,0,7,0,10,6,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106572 : Forces 13 101 11 [1,2,0,7,0,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172500⟩, True.intro⟩, step172501⟩, True.intro⟩, True.intro⟩, step172502⟩, True.intro⟩, step172503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172504 : Forces 13 101 12 [1,2,0,7,0,0,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172505 : Forces 13 101 12 [1,2,11,7,0,0,6,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step172506 : Forces 13 101 12 [1,2,0,7,11,0,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260487 : Forces 13 101 13 [1,2,0,7,0,11,6,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260488 : Forces 13 101 13 [1,2,12,7,0,11,6,10,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step352178 : Forces 13 101 14 [1,2,0,7,12,11,6,10,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352179 : Forces 13 101 14 [1,2,13,7,12,11,6,10,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352180 : Forces 13 101 14 [1,2,0,7,12,11,6,10,8,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260489 : Forces 13 101 13 [1,2,0,7,12,11,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step352178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260490 : Forces 13 101 13 [1,2,0,7,0,11,6,10,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172507 : Forces 13 101 12 [1,2,0,7,0,11,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step260487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260488⟩, True.intro⟩, step260489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172508 : Forces 13 101 12 [1,2,0,7,0,0,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106573 : Forces 13 101 11 [1,2,0,7,0,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172505⟩, True.intro⟩, step172506⟩, step172507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172509 : Forces 13 101 12 [1,2,0,7,0,0,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step172510 : Forces 13 101 12 [1,2,11,7,0,0,6,0,8,10,5,4] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step172511 : Forces 13 101 12 [1,2,0,7,11,0,6,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step260491 : Forces 13 101 13 [1,2,0,7,0,11,6,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260492 : Forces 13 101 13 [1,2,12,7,0,11,6,0,8,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260493 : Forces 13 101 13 [1,2,0,7,12,11,6,0,8,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260494 : Forces 13 101 13 [1,2,0,7,0,11,6,12,8,10,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step172512 : Forces 13 101 12 [1,2,0,7,0,11,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step260491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260492⟩, True.intro⟩, step260493⟩, True.intro⟩, True.intro⟩, step260494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172513 : Forces 13 101 12 [1,2,0,7,0,0,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106574 : Forces 13 101 11 [1,2,0,7,0,0,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172510⟩, True.intro⟩, step172511⟩, step172512⟩, True.intro⟩, step172513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55012 : Forces 13 101 10 [1,2,0,7,0,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106570⟩, True.intro⟩, step106571⟩, step106572⟩, True.intro⟩, step106573⟩, True.intro⟩, step106574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24592 : Forces 13 101 9 [1,2,0,7,0,0,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55012
  decide +kernel

theorem step106575 : Forces 13 101 11 [1,2,0,7,0,0,6,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106576 : Forces 13 101 11 [1,2,10,7,0,0,6,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step106577 : Forces 13 101 11 [1,2,0,7,10,0,6,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step172514 : Forces 13 101 12 [1,2,0,7,0,10,6,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172515 : Forces 13 101 12 [1,2,11,7,0,10,6,0,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260495 : Forces 13 101 13 [1,2,0,7,11,10,6,0,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260496 : Forces 13 101 13 [1,2,12,7,11,10,6,0,0,8,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step260497 : Forces 13 101 13 [1,2,0,7,11,10,6,12,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step405370 : Forces 13 101 15 [1,2,0,7,11,10,6,0,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405371 : Forces 13 101 15 [1,2,14,7,11,10,6,0,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405372 : Forces 13 101 15 [1,2,0,7,11,10,6,14,12,8,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step352181 : Forces 13 101 14 [1,2,0,7,11,10,6,0,12,8,5,4] [] Required := by
  refine splitGap ?_ step405370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260498 : Forces 13 101 13 [1,2,0,7,11,10,6,0,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352181
  decide +kernel

theorem step172516 : Forces 13 101 12 [1,2,0,7,11,10,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step260495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260497⟩, step260498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172517 : Forces 13 101 12 [1,2,0,7,0,10,6,11,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step260499 : Forces 13 101 13 [1,2,0,7,0,10,6,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260500 : Forces 13 101 13 [1,2,12,7,0,10,6,0,11,8,5,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step260501 : Forces 13 101 13 [1,2,0,7,12,10,6,0,11,8,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step260502 : Forces 13 101 13 [1,2,0,7,0,10,6,12,11,8,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step172518 : Forces 13 101 12 [1,2,0,7,0,10,6,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step260499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260500⟩, True.intro⟩, step260501⟩, True.intro⟩, True.intro⟩, step260502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106578 : Forces 13 101 11 [1,2,0,7,0,10,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step172514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172515⟩, True.intro⟩, step172516⟩, True.intro⟩, True.intro⟩, step172517⟩, step172518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172519 : Forces 13 101 12 [1,2,0,7,0,0,6,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172520 : Forces 13 101 12 [1,2,11,7,0,0,6,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260503 : Forces 13 101 13 [1,2,0,7,11,0,6,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260504 : Forces 13 101 13 [1,2,12,7,11,0,6,10,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step260505 : Forces 13 101 13 [1,2,0,7,11,12,6,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step405373 : Forces 13 101 15 [1,2,0,7,11,0,6,10,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405374 : Forces 13 101 15 [1,2,14,7,11,0,6,10,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405375 : Forces 13 101 15 [1,2,0,7,11,14,6,10,12,8,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step352182 : Forces 13 101 14 [1,2,0,7,11,0,6,10,12,8,5,4] [] Required := by
  refine splitGap ?_ step405373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405374⟩, True.intro⟩, True.intro⟩, step405375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260506 : Forces 13 101 13 [1,2,0,7,11,0,6,10,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352182
  decide +kernel

theorem step172521 : Forces 13 101 12 [1,2,0,7,11,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step260503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260504⟩, True.intro⟩, True.intro⟩, step260505⟩, True.intro⟩, True.intro⟩, step260506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172522 : Forces 13 101 12 [1,2,0,7,0,11,6,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172523 : Forces 13 101 12 [1,2,0,7,0,0,6,10,11,8,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106579 : Forces 13 101 11 [1,2,0,7,0,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step172519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172520⟩, True.intro⟩, step172521⟩, step172522⟩, True.intro⟩, True.intro⟩, step172523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172524 : Forces 13 101 12 [1,2,0,7,0,0,6,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step172525 : Forces 13 101 12 [1,2,11,7,0,0,6,0,10,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172526 : Forces 13 101 12 [1,2,0,7,11,0,6,0,10,8,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step172527 : Forces 13 101 12 [1,2,0,7,0,11,6,0,10,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step172528 : Forces 13 101 12 [1,2,0,7,0,0,6,11,10,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step106580 : Forces 13 101 11 [1,2,0,7,0,0,6,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step172524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172525⟩, True.intro⟩, step172526⟩, step172527⟩, True.intro⟩, step172528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55013 : Forces 13 101 10 [1,2,0,7,0,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106576⟩, True.intro⟩, step106577⟩, step106578⟩, True.intro⟩, step106579⟩, step106580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24593 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55013
  decide +kernel

theorem step11063 : Forces 13 101 8 [1,2,0,7,0,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24588⟩, True.intro⟩, step24589⟩, step24590⟩, True.intro⟩, step24591⟩, step24592⟩, step24593⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
