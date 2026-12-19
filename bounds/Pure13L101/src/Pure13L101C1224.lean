import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37008 : Forces 13 101 9 [1,5,0,4,0,3,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37009 : Forces 13 101 9 [1,5,8,4,0,3,0,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step37010 : Forces 13 101 9 [1,5,0,4,8,3,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xba689e39cc),(833,p 0x2a4a52)] ?_
  decide +kernel

theorem step138393 : Forces 13 101 11 [1,5,0,4,0,3,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step138394 : Forces 13 101 11 [1,5,10,4,0,3,8,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step138395 : Forces 13 101 11 [1,5,0,4,10,3,8,0,0,0,7,2] [] Required := by
  refine priced 10001 [(526,p 0x19655250712830841442083c618830c2),(527,p 0x6594c941c420c24418820c2),(2631,p 0xaa64210)] ?_
  decide +kernel

theorem step308270 : Forces 13 101 13 [1,5,0,4,0,3,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step308271 : Forces 13 101 13 [1,5,12,4,0,3,8,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step308272 : Forces 13 101 13 [1,5,0,4,12,3,8,10,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x32c94940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step380552 : Forces 13 101 14 [1,5,0,4,0,3,8,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380553 : Forces 13 101 14 [1,5,13,4,0,3,8,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step380554 : Forces 13 101 14 [1,5,0,4,13,3,8,10,12,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step380555 : Forces 13 101 14 [1,5,0,4,0,3,8,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step308273 : Forces 13 101 13 [1,5,0,4,0,3,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step380552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380553⟩, True.intro⟩, step380554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308274 : Forces 13 101 13 [1,5,0,4,0,3,8,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step215483 : Forces 13 101 12 [1,5,0,4,0,3,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step308270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308271⟩, True.intro⟩, step308272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308273⟩, step308274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138396 : Forces 13 101 11 [1,5,0,4,0,3,8,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step215483
  decide +kernel

theorem step308275 : Forces 13 101 13 [1,5,0,4,0,3,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step308276 : Forces 13 101 13 [1,5,12,4,0,3,8,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x19294926420e21061e3148)] ?_
  decide +kernel

theorem step308277 : Forces 13 101 13 [1,5,0,4,12,3,8,0,10,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step380556 : Forces 13 101 14 [1,5,0,4,0,3,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380557 : Forces 13 101 14 [1,5,13,4,0,3,8,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step380558 : Forces 13 101 14 [1,5,0,4,13,3,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step380559 : Forces 13 101 14 [1,5,0,4,0,3,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step308278 : Forces 13 101 13 [1,5,0,4,0,3,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step380556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380557⟩, True.intro⟩, step380558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380560 : Forces 13 101 14 [1,5,0,4,0,3,8,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380561 : Forces 13 101 14 [1,5,13,4,0,3,8,0,10,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420183 : Forces 13 101 15 [1,5,0,4,13,3,8,0,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420184 : Forces 13 101 15 [1,5,14,4,13,3,8,0,10,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step420185 : Forces 13 101 15 [1,5,0,4,13,3,8,14,10,12,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step380562 : Forces 13 101 14 [1,5,0,4,13,3,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step420183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380563 : Forces 13 101 14 [1,5,0,4,0,3,8,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step308279 : Forces 13 101 13 [1,5,0,4,0,3,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step380560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380561⟩, True.intro⟩, step380562⟩, True.intro⟩, True.intro⟩, step380563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215484 : Forces 13 101 12 [1,5,0,4,0,3,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step308275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308276⟩, True.intro⟩, step308277⟩, True.intro⟩, True.intro⟩, step308278⟩, True.intro⟩, step308279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138397 : Forces 13 101 11 [1,5,0,4,0,3,8,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step215484
  decide +kernel

theorem step308280 : Forces 13 101 13 [1,5,0,4,0,3,8,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308281 : Forces 13 101 13 [1,5,12,4,0,3,8,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308282 : Forces 13 101 13 [1,5,0,4,12,3,8,0,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step380564 : Forces 13 101 14 [1,5,0,4,0,3,8,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380565 : Forces 13 101 14 [1,5,13,4,0,3,8,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380566 : Forces 13 101 14 [1,5,0,4,13,3,8,12,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step380567 : Forces 13 101 14 [1,5,0,4,0,3,8,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step308283 : Forces 13 101 13 [1,5,0,4,0,3,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step380564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380565⟩, True.intro⟩, step380566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380568 : Forces 13 101 14 [1,5,0,4,0,3,8,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380569 : Forces 13 101 14 [1,5,13,4,0,3,8,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380570 : Forces 13 101 14 [1,5,0,4,13,3,8,0,12,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step420186 : Forces 13 101 15 [1,5,0,4,0,3,8,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420187 : Forces 13 101 15 [1,5,14,4,0,3,8,13,12,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step420188 : Forces 13 101 15 [1,5,0,4,14,3,8,13,12,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step380571 : Forces 13 101 14 [1,5,0,4,0,3,8,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step420186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420187⟩, True.intro⟩, step420188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308284 : Forces 13 101 13 [1,5,0,4,0,3,8,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step380568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380569⟩, True.intro⟩, step380570⟩, True.intro⟩, True.intro⟩, step380571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215485 : Forces 13 101 12 [1,5,0,4,0,3,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step308280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308281⟩, True.intro⟩, step308282⟩, True.intro⟩, True.intro⟩, step308283⟩, step308284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138398 : Forces 13 101 11 [1,5,0,4,0,3,8,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step215485
  decide +kernel

theorem step78087 : Forces 13 101 10 [1,5,0,4,0,3,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step138393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138394⟩, True.intro⟩, step138395⟩, True.intro⟩, True.intro⟩, step138396⟩, step138397⟩, step138398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37011 : Forces 13 101 9 [1,5,0,4,0,3,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78087
  decide +kernel

theorem step138399 : Forces 13 101 11 [1,5,0,4,0,3,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138400 : Forces 13 101 11 [1,5,10,4,0,3,0,8,0,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a099273111ca40c51862883142),(4,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step138401 : Forces 13 101 11 [1,5,0,4,10,3,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(417,p 0x1725291e39cc)] ?_
  decide +kernel

theorem step215486 : Forces 13 101 12 [1,5,0,4,0,3,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215487 : Forces 13 101 12 [1,5,11,4,0,3,10,8,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step215488 : Forces 13 101 12 [1,5,0,4,11,3,10,8,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 18 ?_
  decide +kernel

theorem step308285 : Forces 13 101 13 [1,5,0,4,0,3,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308286 : Forces 13 101 13 [1,5,12,4,0,3,10,8,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step308287 : Forces 13 101 13 [1,5,0,4,12,3,10,8,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step308288 : Forces 13 101 13 [1,5,0,4,0,3,10,8,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step215489 : Forces 13 101 12 [1,5,0,4,0,3,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step308285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308286⟩, True.intro⟩, step308287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215490 : Forces 13 101 12 [1,5,0,4,0,3,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step138402 : Forces 13 101 11 [1,5,0,4,0,3,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step215486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215487⟩, True.intro⟩, step215488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215489⟩, step215490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215491 : Forces 13 101 12 [1,5,0,4,0,3,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215492 : Forces 13 101 12 [1,5,11,4,0,3,0,8,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step215493 : Forces 13 101 12 [1,5,0,4,11,3,0,8,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step308289 : Forces 13 101 13 [1,5,0,4,0,3,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308290 : Forces 13 101 13 [1,5,12,4,0,3,11,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step308291 : Forces 13 101 13 [1,5,0,4,12,3,11,8,10,0,7,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step308292 : Forces 13 101 13 [1,5,0,4,0,3,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step215494 : Forces 13 101 12 [1,5,0,4,0,3,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step308289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308290⟩, True.intro⟩, step308291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215495 : Forces 13 101 12 [1,5,0,4,0,3,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step138403 : Forces 13 101 11 [1,5,0,4,0,3,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step215491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215492⟩, True.intro⟩, step215493⟩, True.intro⟩, step215494⟩, True.intro⟩, True.intro⟩, step215495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215496 : Forces 13 101 12 [1,5,0,4,0,3,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215497 : Forces 13 101 12 [1,5,11,4,0,3,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step308293 : Forces 13 101 13 [1,5,0,4,11,3,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308294 : Forces 13 101 13 [1,5,12,4,11,3,0,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308295 : Forces 13 101 13 [1,5,0,4,11,3,12,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step380572 : Forces 13 101 14 [1,5,0,4,11,3,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380573 : Forces 13 101 14 [1,5,13,4,11,3,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380574 : Forces 13 101 14 [1,5,0,4,11,3,13,8,12,10,7,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step308296 : Forces 13 101 13 [1,5,0,4,11,3,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step380572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215498 : Forces 13 101 12 [1,5,0,4,11,3,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step308293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308295⟩, True.intro⟩, step308296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215499 : Forces 13 101 12 [1,5,0,4,0,3,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215500 : Forces 13 101 12 [1,5,0,4,0,3,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step138404 : Forces 13 101 11 [1,5,0,4,0,3,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step215496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215497⟩, True.intro⟩, step215498⟩, True.intro⟩, step215499⟩, True.intro⟩, step215500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78088 : Forces 13 101 10 [1,5,0,4,0,3,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step138399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138400⟩, True.intro⟩, step138401⟩, True.intro⟩, step138402⟩, True.intro⟩, step138403⟩, step138404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37012 : Forces 13 101 9 [1,5,0,4,0,3,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78088
  decide +kernel

theorem step138405 : Forces 13 101 11 [1,5,0,4,0,3,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138406 : Forces 13 101 11 [1,5,10,4,0,3,0,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step215501 : Forces 13 101 12 [1,5,0,4,10,3,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215502 : Forces 13 101 12 [1,5,11,4,10,3,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 6 17 ?_
  decide +kernel

theorem step215503 : Forces 13 101 12 [1,5,0,4,10,3,11,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step215504 : Forces 13 101 12 [1,5,0,4,10,3,0,11,8,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step308297 : Forces 13 101 13 [1,5,0,4,10,3,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step308298 : Forces 13 101 13 [1,5,12,4,10,3,0,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step447125 : Forces 13 101 17 [1,5,0,4,10,3,12,0,8,11,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447126 : Forces 13 101 17 [1,5,16,4,10,3,12,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step447127 : Forces 13 101 17 [1,5,0,4,10,3,12,16,8,11,7,2] [] Required := by
  refine collision 6 8 8 12 28 ?_
  decide +kernel

theorem step439347 : Forces 13 101 16 [1,5,0,4,10,3,12,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step447125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420189 : Forces 13 101 15 [1,5,0,4,10,3,12,0,8,11,7,2] [] Required := by
  refine advance 5 7 ?_ step439347
  decide +kernel

theorem step380575 : Forces 13 101 14 [1,5,0,4,10,3,12,0,8,11,7,2] [] Required := by
  refine advance 3 5 ?_ step420189
  decide +kernel

theorem step308299 : Forces 13 101 13 [1,5,0,4,10,3,12,0,8,11,7,2] [] Required := by
  refine advance 4 6 ?_ step380575
  decide +kernel

theorem step308300 : Forces 13 101 13 [1,5,0,4,10,3,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215505 : Forces 13 101 12 [1,5,0,4,10,3,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step308297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308299⟩, step308300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138407 : Forces 13 101 11 [1,5,0,4,10,3,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step215501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215503⟩, step215504⟩, True.intro⟩, step215505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215506 : Forces 13 101 12 [1,5,0,4,0,3,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step215507 : Forces 13 101 12 [1,5,11,4,0,3,10,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x19294926420e21061a3148)] ?_
  decide +kernel

theorem step308301 : Forces 13 101 13 [1,5,0,4,11,3,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step308302 : Forces 13 101 13 [1,5,12,4,11,3,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 6 18 ?_
  decide +kernel

theorem step308303 : Forces 13 101 13 [1,5,0,4,11,3,10,12,8,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step447128 : Forces 13 101 17 [1,5,0,4,11,3,10,0,8,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447129 : Forces 13 101 17 [1,5,16,4,11,3,10,0,8,12,7,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step447130 : Forces 13 101 17 [1,5,0,4,11,3,10,16,8,12,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439348 : Forces 13 101 16 [1,5,0,4,11,3,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step447128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420190 : Forces 13 101 15 [1,5,0,4,11,3,10,0,8,12,7,2] [] Required := by
  refine advance 3 5 ?_ step439348
  decide +kernel

theorem step380576 : Forces 13 101 14 [1,5,0,4,11,3,10,0,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step420190
  decide +kernel

theorem step308304 : Forces 13 101 13 [1,5,0,4,11,3,10,0,8,12,7,2] [] Required := by
  refine advance 5 7 ?_ step380576
  decide +kernel

theorem step215508 : Forces 13 101 12 [1,5,0,4,11,3,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step308301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308303⟩, True.intro⟩, step308304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308305 : Forces 13 101 13 [1,5,0,4,0,3,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308306 : Forces 13 101 13 [1,5,12,4,0,3,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step308307 : Forces 13 101 13 [1,5,0,4,12,3,10,11,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step308308 : Forces 13 101 13 [1,5,0,4,0,3,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step215509 : Forces 13 101 12 [1,5,0,4,0,3,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step308305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308306⟩, True.intro⟩, step308307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308309 : Forces 13 101 13 [1,5,0,4,0,3,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308310 : Forces 13 101 13 [1,5,12,4,0,3,10,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step308311 : Forces 13 101 13 [1,5,0,4,12,3,10,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step308312 : Forces 13 101 13 [1,5,0,4,0,3,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215510 : Forces 13 101 12 [1,5,0,4,0,3,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step308309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308310⟩, True.intro⟩, step308311⟩, True.intro⟩, True.intro⟩, step308312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138408 : Forces 13 101 11 [1,5,0,4,0,3,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step215506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215507⟩, True.intro⟩, step215508⟩, True.intro⟩, True.intro⟩, step215509⟩, True.intro⟩, step215510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215511 : Forces 13 101 12 [1,5,0,4,0,3,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215512 : Forces 13 101 12 [1,5,11,4,0,3,0,10,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step215513 : Forces 13 101 12 [1,5,0,4,11,3,0,10,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step308313 : Forces 13 101 13 [1,5,0,4,0,3,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308314 : Forces 13 101 13 [1,5,12,4,0,3,11,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step308315 : Forces 13 101 13 [1,5,0,4,12,3,11,10,8,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step308316 : Forces 13 101 13 [1,5,0,4,0,3,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step215514 : Forces 13 101 12 [1,5,0,4,0,3,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step308313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308314⟩, True.intro⟩, step308315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215515 : Forces 13 101 12 [1,5,0,4,0,3,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step138409 : Forces 13 101 11 [1,5,0,4,0,3,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step215511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215512⟩, True.intro⟩, step215513⟩, True.intro⟩, step215514⟩, True.intro⟩, True.intro⟩, step215515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215516 : Forces 13 101 12 [1,5,0,4,0,3,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215517 : Forces 13 101 12 [1,5,11,4,0,3,0,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step215518 : Forces 13 101 12 [1,5,0,4,11,3,0,0,8,10,7,2] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step308317 : Forces 13 101 13 [1,5,0,4,0,3,11,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308318 : Forces 13 101 13 [1,5,12,4,0,3,11,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308319 : Forces 13 101 13 [1,5,0,4,12,3,11,0,8,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308320 : Forces 13 101 13 [1,5,0,4,0,3,11,12,8,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step215519 : Forces 13 101 12 [1,5,0,4,0,3,11,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step308317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308318⟩, True.intro⟩, step308319⟩, True.intro⟩, True.intro⟩, step308320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215520 : Forces 13 101 12 [1,5,0,4,0,3,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step138410 : Forces 13 101 11 [1,5,0,4,0,3,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step215516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215517⟩, True.intro⟩, step215518⟩, True.intro⟩, step215519⟩, step215520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78089 : Forces 13 101 10 [1,5,0,4,0,3,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step138405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138406⟩, True.intro⟩, step138407⟩, True.intro⟩, step138408⟩, step138409⟩, True.intro⟩, step138410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37013 : Forces 13 101 9 [1,5,0,4,0,3,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78089
  decide +kernel

theorem step138411 : Forces 13 101 11 [1,5,0,4,0,3,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138412 : Forces 13 101 11 [1,5,10,4,0,3,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step138413 : Forces 13 101 11 [1,5,0,4,10,3,0,0,0,8,7,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step215521 : Forces 13 101 12 [1,5,0,4,0,3,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215522 : Forces 13 101 12 [1,5,11,4,0,3,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215523 : Forces 13 101 12 [1,5,0,4,11,3,10,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step308321 : Forces 13 101 13 [1,5,0,4,0,3,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308322 : Forces 13 101 13 [1,5,12,4,0,3,10,11,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308323 : Forces 13 101 13 [1,5,0,4,12,3,10,11,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step420191 : Forces 13 101 15 [1,5,0,4,0,3,10,11,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420192 : Forces 13 101 15 [1,5,14,4,0,3,10,11,12,8,7,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step420193 : Forces 13 101 15 [1,5,0,4,14,3,10,11,12,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380577 : Forces 13 101 14 [1,5,0,4,0,3,10,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step420191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420192⟩, True.intro⟩, step420193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308324 : Forces 13 101 13 [1,5,0,4,0,3,10,11,12,8,7,2] [] Required := by
  refine advance 5 7 ?_ step380577
  decide +kernel

theorem step215524 : Forces 13 101 12 [1,5,0,4,0,3,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step308321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308322⟩, True.intro⟩, step308323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308325 : Forces 13 101 13 [1,5,0,4,0,3,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308326 : Forces 13 101 13 [1,5,12,4,0,3,10,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308327 : Forces 13 101 13 [1,5,0,4,12,3,10,0,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step420194 : Forces 13 101 15 [1,5,0,4,0,3,10,12,11,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420195 : Forces 13 101 15 [1,5,14,4,0,3,10,12,11,8,7,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step420196 : Forces 13 101 15 [1,5,0,4,14,3,10,12,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380578 : Forces 13 101 14 [1,5,0,4,0,3,10,12,11,8,7,2] [] Required := by
  refine splitGap ?_ step420194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420195⟩, True.intro⟩, step420196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308328 : Forces 13 101 13 [1,5,0,4,0,3,10,12,11,8,7,2] [] Required := by
  refine advance 5 7 ?_ step380578
  decide +kernel

theorem step215525 : Forces 13 101 12 [1,5,0,4,0,3,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step308325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308326⟩, True.intro⟩, step308327⟩, True.intro⟩, True.intro⟩, step308328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138414 : Forces 13 101 11 [1,5,0,4,0,3,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step215521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215522⟩, True.intro⟩, step215523⟩, True.intro⟩, True.intro⟩, step215524⟩, step215525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215526 : Forces 13 101 12 [1,5,0,4,0,3,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215527 : Forces 13 101 12 [1,5,11,4,0,3,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215528 : Forces 13 101 12 [1,5,0,4,11,3,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step308329 : Forces 13 101 13 [1,5,0,4,0,3,11,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308330 : Forces 13 101 13 [1,5,12,4,0,3,11,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308331 : Forces 13 101 13 [1,5,0,4,12,3,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step380579 : Forces 13 101 14 [1,5,0,4,0,3,11,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380580 : Forces 13 101 14 [1,5,13,4,0,3,11,10,12,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step380581 : Forces 13 101 14 [1,5,0,4,13,3,11,10,12,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step308332 : Forces 13 101 13 [1,5,0,4,0,3,11,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step380579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380580⟩, True.intro⟩, step380581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215529 : Forces 13 101 12 [1,5,0,4,0,3,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step308329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308330⟩, True.intro⟩, step308331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308333 : Forces 13 101 13 [1,5,0,4,0,3,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308334 : Forces 13 101 13 [1,5,12,4,0,3,0,10,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308335 : Forces 13 101 13 [1,5,0,4,12,3,0,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308336 : Forces 13 101 13 [1,5,0,4,0,3,12,10,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215530 : Forces 13 101 12 [1,5,0,4,0,3,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step308333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308334⟩, True.intro⟩, step308335⟩, True.intro⟩, step308336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138415 : Forces 13 101 11 [1,5,0,4,0,3,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step215526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215527⟩, True.intro⟩, step215528⟩, True.intro⟩, step215529⟩, True.intro⟩, step215530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215531 : Forces 13 101 12 [1,5,0,4,0,3,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215532 : Forces 13 101 12 [1,5,11,4,0,3,0,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215533 : Forces 13 101 12 [1,5,0,4,11,3,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step308337 : Forces 13 101 13 [1,5,0,4,0,3,11,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308338 : Forces 13 101 13 [1,5,12,4,0,3,11,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308339 : Forces 13 101 13 [1,5,0,4,12,3,11,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step380582 : Forces 13 101 14 [1,5,0,4,0,3,11,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380583 : Forces 13 101 14 [1,5,13,4,0,3,11,12,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step380584 : Forces 13 101 14 [1,5,0,4,13,3,11,12,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step308340 : Forces 13 101 13 [1,5,0,4,0,3,11,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step380582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380583⟩, True.intro⟩, step380584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215534 : Forces 13 101 12 [1,5,0,4,0,3,11,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step308337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308338⟩, True.intro⟩, step308339⟩, True.intro⟩, True.intro⟩, step308340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308341 : Forces 13 101 13 [1,5,0,4,0,3,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308342 : Forces 13 101 13 [1,5,12,4,0,3,0,11,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308343 : Forces 13 101 13 [1,5,0,4,12,3,0,11,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308344 : Forces 13 101 13 [1,5,0,4,0,3,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215535 : Forces 13 101 12 [1,5,0,4,0,3,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step308341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308342⟩, True.intro⟩, step308343⟩, True.intro⟩, step308344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138416 : Forces 13 101 11 [1,5,0,4,0,3,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step215531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215532⟩, True.intro⟩, step215533⟩, True.intro⟩, step215534⟩, step215535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78090 : Forces 13 101 10 [1,5,0,4,0,3,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step138411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138412⟩, True.intro⟩, step138413⟩, True.intro⟩, step138414⟩, step138415⟩, step138416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37014 : Forces 13 101 9 [1,5,0,4,0,3,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step78090
  decide +kernel

theorem step16582 : Forces 13 101 8 [1,5,0,4,0,3,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step37008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37009⟩, True.intro⟩, step37010⟩, True.intro⟩, step37011⟩, step37012⟩, step37013⟩, step37014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2991 : Forces 13 101 6 [1,0,5,4,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x196595d324e61e314818a3122082),(417,p 0x196554d120e61e314818a3122082),(417,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step2992 : Forces 13 101 6 [1,0,0,4,5,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step7588 : Forces 13 101 7 [1,0,0,4,0,3,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c4472905962882),(1,p 0x196594c941c420c3c62904922082),(1,p 0xcb29a6420e34529038e1882)] ?_
  decide +kernel

theorem step7589 : Forces 13 101 7 [1,6,0,4,0,3,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x64a5284210)] ?_
  decide +kernel

theorem step7590 : Forces 13 101 7 [1,0,6,4,0,3,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7591 : Forces 13 101 7 [1,0,0,4,6,3,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65965925071283084145962882),(1,p 0x32cb299283884184922082),(1,p 0x196534c841c38e1882)] ?_
  decide +kernel

theorem step7592 : Forces 13 101 7 [1,0,0,4,0,3,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7593 : Forces 13 101 7 [1,0,0,4,0,3,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7594 : Forces 13 101 7 [1,0,0,4,0,3,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(155,p 0xc98b51964c41c620c4c829089e3882),(897,p 0xc98b51954941c420c3c72904922082),(207,p 0xc98b5174c841c420c3c72904922082),(86,p 0xc98b5154c841c420c3c62904922082),(379,p 0xc96b50842038a1082),(121,p 0x62d621080a1082)] ?_
  decide +kernel

theorem step7595 : Forces 13 101 7 [1,0,0,4,0,3,5,0,0,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step2993 : Forces 13 101 6 [1,0,0,4,0,3,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7589⟩, step7590⟩, True.intro⟩, step7591⟩, True.intro⟩, True.intro⟩, step7592⟩, step7593⟩, step7594⟩, step7595⟩, True.intro⟩
  decide +kernel

end Pure13L101
