import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72586 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72587 : Forces 13 101 10 [1,3,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step131842 : Forces 13 101 11 [1,3,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131843 : Forces 13 101 11 [1,3,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step207483 : Forces 13 101 12 [1,3,0,8,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207484 : Forces 13 101 12 [1,3,11,8,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step207485 : Forces 13 101 12 [1,3,0,8,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step299306 : Forces 13 101 13 [1,3,0,8,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299307 : Forces 13 101 13 [1,3,12,8,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step375106 : Forces 13 101 14 [1,3,0,8,9,10,6,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375107 : Forces 13 101 14 [1,3,13,8,9,10,6,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step375108 : Forces 13 101 14 [1,3,0,8,9,10,6,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step299308 : Forces 13 101 13 [1,3,0,8,9,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step375106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299309 : Forces 13 101 13 [1,3,0,8,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207486 : Forces 13 101 12 [1,3,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299308⟩, True.intro⟩, step299309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207487 : Forces 13 101 12 [1,3,0,8,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131844 : Forces 13 101 11 [1,3,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207485⟩, step207486⟩, step207487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207488 : Forces 13 101 12 [1,3,0,8,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299310 : Forces 13 101 13 [1,3,11,8,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step299311 : Forces 13 101 13 [1,3,11,8,9,12,6,10,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step299312 : Forces 13 101 13 [1,3,11,8,9,0,6,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step299313 : Forces 13 101 13 [1,3,11,8,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207489 : Forces 13 101 12 [1,3,11,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299311⟩, True.intro⟩, True.intro⟩, step299312⟩, step299313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207490 : Forces 13 101 12 [1,3,0,8,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step299314 : Forces 13 101 13 [1,3,0,8,9,0,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299315 : Forces 13 101 13 [1,3,12,8,9,0,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299316 : Forces 13 101 13 [1,3,0,8,9,12,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299317 : Forces 13 101 13 [1,3,0,8,9,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207491 : Forces 13 101 12 [1,3,0,8,9,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299315⟩, True.intro⟩, True.intro⟩, step299316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207492 : Forces 13 101 12 [1,3,0,8,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131845 : Forces 13 101 11 [1,3,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207489⟩, True.intro⟩, True.intro⟩, step207490⟩, True.intro⟩, True.intro⟩, step207491⟩, step207492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207493 : Forces 13 101 12 [1,3,0,8,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207494 : Forces 13 101 12 [1,3,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step207495 : Forces 13 101 12 [1,3,0,8,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step207496 : Forces 13 101 12 [1,3,0,8,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step299318 : Forces 13 101 13 [1,3,0,8,9,0,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299319 : Forces 13 101 13 [1,3,12,8,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299320 : Forces 13 101 13 [1,3,0,8,9,12,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step299321 : Forces 13 101 13 [1,3,0,8,9,0,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207497 : Forces 13 101 12 [1,3,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299319⟩, True.intro⟩, True.intro⟩, step299320⟩, True.intro⟩, step299321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131846 : Forces 13 101 11 [1,3,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207494⟩, True.intro⟩, True.intro⟩, step207495⟩, True.intro⟩, step207496⟩, True.intro⟩, step207497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131847 : Forces 13 101 11 [1,3,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72588 : Forces 13 101 10 [1,3,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131843⟩, True.intro⟩, True.intro⟩, step131844⟩, True.intro⟩, step131845⟩, step131846⟩, step131847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131848 : Forces 13 101 11 [1,3,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131849 : Forces 13 101 11 [1,3,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step207498 : Forces 13 101 12 [1,3,0,8,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207499 : Forces 13 101 12 [1,3,11,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299322 : Forces 13 101 13 [1,3,0,8,10,9,6,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299323 : Forces 13 101 13 [1,3,12,8,10,9,6,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step375109 : Forces 13 101 14 [1,3,0,8,10,9,6,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375110 : Forces 13 101 14 [1,3,13,8,10,9,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375111 : Forces 13 101 14 [1,3,0,8,10,9,6,11,12,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step299324 : Forces 13 101 13 [1,3,0,8,10,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step375109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299325 : Forces 13 101 13 [1,3,0,8,10,9,6,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207500 : Forces 13 101 12 [1,3,0,8,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step299322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299324⟩, step299325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299326 : Forces 13 101 13 [1,3,0,8,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299327 : Forces 13 101 13 [1,3,12,8,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299328 : Forces 13 101 13 [1,3,0,8,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step299329 : Forces 13 101 13 [1,3,0,8,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207501 : Forces 13 101 12 [1,3,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step299326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299328⟩, True.intro⟩, step299329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207502 : Forces 13 101 12 [1,3,0,8,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131850 : Forces 13 101 11 [1,3,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207500⟩, step207501⟩, step207502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207503 : Forces 13 101 12 [1,3,0,8,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207504 : Forces 13 101 12 [1,3,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299330 : Forces 13 101 13 [1,3,0,8,11,9,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299331 : Forces 13 101 13 [1,3,12,8,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299332 : Forces 13 101 13 [1,3,0,8,11,9,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299333 : Forces 13 101 13 [1,3,0,8,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207505 : Forces 13 101 12 [1,3,0,8,11,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step299330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299332⟩, step299333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299334 : Forces 13 101 13 [1,3,0,8,0,9,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299335 : Forces 13 101 13 [1,3,12,8,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299336 : Forces 13 101 13 [1,3,0,8,12,9,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step375112 : Forces 13 101 14 [1,3,0,8,0,9,6,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375113 : Forces 13 101 14 [1,3,13,8,0,9,6,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375114 : Forces 13 101 14 [1,3,0,8,13,9,6,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step299337 : Forces 13 101 13 [1,3,0,8,0,9,6,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step375112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375113⟩, True.intro⟩, step375114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207506 : Forces 13 101 12 [1,3,0,8,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step299334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299335⟩, True.intro⟩, step299336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207507 : Forces 13 101 12 [1,3,0,8,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131851 : Forces 13 101 11 [1,3,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207504⟩, True.intro⟩, step207505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207506⟩, step207507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207508 : Forces 13 101 12 [1,3,0,8,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207509 : Forces 13 101 12 [1,3,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299338 : Forces 13 101 13 [1,3,0,8,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299339 : Forces 13 101 13 [1,3,12,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299340 : Forces 13 101 13 [1,3,0,8,11,9,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299341 : Forces 13 101 13 [1,3,0,8,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207510 : Forces 13 101 12 [1,3,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step299338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299340⟩, True.intro⟩, step299341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299342 : Forces 13 101 13 [1,3,0,8,0,9,6,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299343 : Forces 13 101 13 [1,3,12,8,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299344 : Forces 13 101 13 [1,3,0,8,12,9,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299345 : Forces 13 101 13 [1,3,0,8,0,9,6,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207511 : Forces 13 101 12 [1,3,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step299342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299343⟩, True.intro⟩, step299344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299346 : Forces 13 101 13 [1,3,0,8,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299347 : Forces 13 101 13 [1,3,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299348 : Forces 13 101 13 [1,3,0,8,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step299349 : Forces 13 101 13 [1,3,0,8,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207512 : Forces 13 101 12 [1,3,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step299346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299347⟩, True.intro⟩, step299348⟩, True.intro⟩, True.intro⟩, step299349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131852 : Forces 13 101 11 [1,3,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207509⟩, True.intro⟩, step207510⟩, True.intro⟩, True.intro⟩, step207511⟩, True.intro⟩, step207512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131853 : Forces 13 101 11 [1,3,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72589 : Forces 13 101 10 [1,3,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131849⟩, True.intro⟩, step131850⟩, True.intro⟩, True.intro⟩, step131851⟩, step131852⟩, step131853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131854 : Forces 13 101 11 [1,3,0,8,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step131855 : Forces 13 101 11 [1,3,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step207513 : Forces 13 101 12 [1,3,0,8,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step207514 : Forces 13 101 12 [1,3,11,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299350 : Forces 13 101 13 [1,3,0,8,10,11,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299351 : Forces 13 101 13 [1,3,12,8,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299352 : Forces 13 101 13 [1,3,0,8,10,11,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299353 : Forces 13 101 13 [1,3,0,8,10,11,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207515 : Forces 13 101 12 [1,3,0,8,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299352⟩, step299353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299354 : Forces 13 101 13 [1,3,0,8,10,0,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299355 : Forces 13 101 13 [1,3,12,8,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299356 : Forces 13 101 13 [1,3,0,8,10,12,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step375115 : Forces 13 101 14 [1,3,0,8,10,0,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375116 : Forces 13 101 14 [1,3,13,8,10,0,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375117 : Forces 13 101 14 [1,3,0,8,10,13,6,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step299357 : Forces 13 101 13 [1,3,0,8,10,0,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step375115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375116⟩, True.intro⟩, True.intro⟩, step375117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207516 : Forces 13 101 12 [1,3,0,8,10,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299355⟩, True.intro⟩, True.intro⟩, step299356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207517 : Forces 13 101 12 [1,3,0,8,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131856 : Forces 13 101 11 [1,3,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207514⟩, True.intro⟩, True.intro⟩, step207515⟩, True.intro⟩, True.intro⟩, step207516⟩, step207517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207518 : Forces 13 101 12 [1,3,0,8,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207519 : Forces 13 101 12 [1,3,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299358 : Forces 13 101 13 [1,3,0,8,11,10,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299359 : Forces 13 101 13 [1,3,12,8,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299360 : Forces 13 101 13 [1,3,0,8,11,10,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299361 : Forces 13 101 13 [1,3,0,8,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207520 : Forces 13 101 12 [1,3,0,8,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step299358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299360⟩, step299361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299362 : Forces 13 101 13 [1,3,0,8,0,10,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299363 : Forces 13 101 13 [1,3,12,8,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299364 : Forces 13 101 13 [1,3,0,8,12,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step375118 : Forces 13 101 14 [1,3,0,8,0,10,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375119 : Forces 13 101 14 [1,3,13,8,0,10,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375120 : Forces 13 101 14 [1,3,0,8,13,10,6,9,11,12,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step299365 : Forces 13 101 13 [1,3,0,8,0,10,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step375118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375119⟩, True.intro⟩, step375120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207521 : Forces 13 101 12 [1,3,0,8,0,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step299362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299363⟩, True.intro⟩, step299364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207522 : Forces 13 101 12 [1,3,0,8,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131857 : Forces 13 101 11 [1,3,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207519⟩, True.intro⟩, step207520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207521⟩, step207522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207523 : Forces 13 101 12 [1,3,0,8,0,0,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207524 : Forces 13 101 12 [1,3,11,8,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207525 : Forces 13 101 12 [1,3,0,8,11,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step299366 : Forces 13 101 13 [1,3,0,8,0,11,6,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299367 : Forces 13 101 13 [1,3,12,8,0,11,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375121 : Forces 13 101 14 [1,3,0,8,12,11,6,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375122 : Forces 13 101 14 [1,3,13,8,12,11,6,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375123 : Forces 13 101 14 [1,3,0,8,12,11,6,9,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299368 : Forces 13 101 13 [1,3,0,8,12,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step375121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299369 : Forces 13 101 13 [1,3,0,8,0,11,6,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207526 : Forces 13 101 12 [1,3,0,8,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step299366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299367⟩, True.intro⟩, step299368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299370 : Forces 13 101 13 [1,3,0,8,0,0,6,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step299371 : Forces 13 101 13 [1,3,12,8,0,0,6,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375124 : Forces 13 101 14 [1,3,0,8,12,0,6,9,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375125 : Forces 13 101 14 [1,3,13,8,12,0,6,9,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375126 : Forces 13 101 14 [1,3,0,8,12,13,6,9,10,11,5,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step299372 : Forces 13 101 13 [1,3,0,8,12,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step375124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375125⟩, True.intro⟩, True.intro⟩, step375126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299373 : Forces 13 101 13 [1,3,0,8,0,12,6,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207527 : Forces 13 101 12 [1,3,0,8,0,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step299370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299371⟩, True.intro⟩, step299372⟩, step299373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131858 : Forces 13 101 11 [1,3,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207524⟩, True.intro⟩, step207525⟩, step207526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131859 : Forces 13 101 11 [1,3,0,8,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72590 : Forces 13 101 10 [1,3,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131855⟩, True.intro⟩, step131856⟩, step131857⟩, True.intro⟩, True.intro⟩, step131858⟩, step131859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131860 : Forces 13 101 11 [1,3,0,8,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207528 : Forces 13 101 12 [1,3,10,8,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step207529 : Forces 13 101 12 [1,3,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step299374 : Forces 13 101 13 [1,3,10,8,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step299375 : Forces 13 101 13 [1,3,10,8,12,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step299376 : Forces 13 101 13 [1,3,10,8,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step299377 : Forces 13 101 13 [1,3,10,8,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207530 : Forces 13 101 12 [1,3,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299375⟩, True.intro⟩, True.intro⟩, step299376⟩, True.intro⟩, step299377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207531 : Forces 13 101 12 [1,3,10,8,0,0,6,11,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step207532 : Forces 13 101 12 [1,3,10,8,0,0,6,0,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step131861 : Forces 13 101 11 [1,3,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207529⟩, step207530⟩, True.intro⟩, step207531⟩, True.intro⟩, step207532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207533 : Forces 13 101 12 [1,3,0,8,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299378 : Forces 13 101 13 [1,3,11,8,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299379 : Forces 13 101 13 [1,3,11,8,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step299380 : Forces 13 101 13 [1,3,11,8,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step299381 : Forces 13 101 13 [1,3,11,8,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207534 : Forces 13 101 12 [1,3,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299379⟩, True.intro⟩, step299380⟩, True.intro⟩, step299381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299382 : Forces 13 101 13 [1,3,0,8,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375127 : Forces 13 101 14 [1,3,12,8,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375128 : Forces 13 101 14 [1,3,12,8,10,11,6,13,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step375129 : Forces 13 101 14 [1,3,12,8,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step299383 : Forces 13 101 13 [1,3,12,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step375127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375128⟩, True.intro⟩, step375129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299384 : Forces 13 101 13 [1,3,0,8,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299385 : Forces 13 101 13 [1,3,0,8,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207535 : Forces 13 101 12 [1,3,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299384⟩, True.intro⟩, step299385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299386 : Forces 13 101 13 [1,3,0,8,10,0,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299387 : Forces 13 101 13 [1,3,12,8,10,0,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299388 : Forces 13 101 13 [1,3,0,8,10,12,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step299389 : Forces 13 101 13 [1,3,0,8,10,0,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207536 : Forces 13 101 12 [1,3,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299387⟩, True.intro⟩, True.intro⟩, step299388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207537 : Forces 13 101 12 [1,3,0,8,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131862 : Forces 13 101 11 [1,3,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207534⟩, True.intro⟩, True.intro⟩, step207535⟩, True.intro⟩, step207536⟩, True.intro⟩, step207537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207538 : Forces 13 101 12 [1,3,0,8,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step299390 : Forces 13 101 13 [1,3,11,8,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step299391 : Forces 13 101 13 [1,3,11,8,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step375130 : Forces 13 101 14 [1,3,11,8,0,10,6,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step375131 : Forces 13 101 14 [1,3,11,8,13,10,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375132 : Forces 13 101 14 [1,3,11,8,0,10,6,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step299392 : Forces 13 101 13 [1,3,11,8,0,10,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step375130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299393 : Forces 13 101 13 [1,3,11,8,0,10,6,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207539 : Forces 13 101 12 [1,3,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299391⟩, True.intro⟩, True.intro⟩, step299392⟩, True.intro⟩, step299393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299394 : Forces 13 101 13 [1,3,0,8,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299395 : Forces 13 101 13 [1,3,12,8,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299396 : Forces 13 101 13 [1,3,0,8,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step299397 : Forces 13 101 13 [1,3,0,8,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207540 : Forces 13 101 12 [1,3,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step299394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299396⟩, True.intro⟩, step299397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299398 : Forces 13 101 13 [1,3,0,8,0,10,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299399 : Forces 13 101 13 [1,3,12,8,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299400 : Forces 13 101 13 [1,3,0,8,12,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299401 : Forces 13 101 13 [1,3,0,8,0,10,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207541 : Forces 13 101 12 [1,3,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step299398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299399⟩, True.intro⟩, step299400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207542 : Forces 13 101 12 [1,3,0,8,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131863 : Forces 13 101 11 [1,3,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207539⟩, True.intro⟩, step207540⟩, True.intro⟩, True.intro⟩, step207541⟩, True.intro⟩, step207542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207543 : Forces 13 101 12 [1,3,0,8,0,0,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207544 : Forces 13 101 12 [1,3,11,8,0,0,6,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207545 : Forces 13 101 12 [1,3,0,8,11,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step299402 : Forces 13 101 13 [1,3,0,8,0,11,6,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299403 : Forces 13 101 13 [1,3,12,8,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375133 : Forces 13 101 14 [1,3,0,8,12,11,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375134 : Forces 13 101 14 [1,3,13,8,12,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375135 : Forces 13 101 14 [1,3,0,8,12,11,6,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299404 : Forces 13 101 13 [1,3,0,8,12,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step375133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299405 : Forces 13 101 13 [1,3,0,8,0,11,6,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207546 : Forces 13 101 12 [1,3,0,8,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step299402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299403⟩, True.intro⟩, step299404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207547 : Forces 13 101 12 [1,3,0,8,0,0,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step131864 : Forces 13 101 11 [1,3,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207544⟩, True.intro⟩, step207545⟩, step207546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207548 : Forces 13 101 12 [1,3,0,8,0,0,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207549 : Forces 13 101 12 [1,3,11,8,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207550 : Forces 13 101 12 [1,3,0,8,11,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step207551 : Forces 13 101 12 [1,3,0,8,0,11,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step207552 : Forces 13 101 12 [1,3,0,8,0,0,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step131865 : Forces 13 101 11 [1,3,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207549⟩, True.intro⟩, step207550⟩, step207551⟩, True.intro⟩, step207552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72591 : Forces 13 101 10 [1,3,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131861⟩, True.intro⟩, step131862⟩, step131863⟩, True.intro⟩, step131864⟩, True.intro⟩, step131865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131866 : Forces 13 101 11 [1,3,0,8,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131867 : Forces 13 101 11 [1,3,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step207553 : Forces 13 101 12 [1,3,0,8,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207554 : Forces 13 101 12 [1,3,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299406 : Forces 13 101 13 [1,3,0,8,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299407 : Forces 13 101 13 [1,3,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299408 : Forces 13 101 13 [1,3,0,8,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step299409 : Forces 13 101 13 [1,3,0,8,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step207555 : Forces 13 101 12 [1,3,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step299406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299408⟩, step299409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299410 : Forces 13 101 13 [1,3,0,8,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299411 : Forces 13 101 13 [1,3,12,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299412 : Forces 13 101 13 [1,3,0,8,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step375136 : Forces 13 101 14 [1,3,0,8,10,0,6,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375137 : Forces 13 101 14 [1,3,13,8,10,0,6,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375138 : Forces 13 101 14 [1,3,0,8,10,13,6,11,12,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step299413 : Forces 13 101 13 [1,3,0,8,10,0,6,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step375136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375137⟩, True.intro⟩, True.intro⟩, step375138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207556 : Forces 13 101 12 [1,3,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step299410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299411⟩, True.intro⟩, True.intro⟩, step299412⟩, True.intro⟩, True.intro⟩, step299413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299414 : Forces 13 101 13 [1,3,0,8,10,0,6,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299415 : Forces 13 101 13 [1,3,12,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299416 : Forces 13 101 13 [1,3,0,8,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step299417 : Forces 13 101 13 [1,3,0,8,10,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step207557 : Forces 13 101 12 [1,3,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step299414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299415⟩, True.intro⟩, True.intro⟩, step299416⟩, True.intro⟩, step299417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131868 : Forces 13 101 11 [1,3,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step207553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207554⟩, True.intro⟩, True.intro⟩, step207555⟩, True.intro⟩, step207556⟩, step207557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131869 : Forces 13 101 11 [1,3,0,8,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step131870 : Forces 13 101 11 [1,3,0,8,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step207558 : Forces 13 101 12 [1,3,0,8,0,0,6,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207559 : Forces 13 101 12 [1,3,11,8,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step207560 : Forces 13 101 12 [1,3,0,8,11,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step299418 : Forces 13 101 13 [1,3,0,8,0,11,6,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299419 : Forces 13 101 13 [1,3,12,8,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375139 : Forces 13 101 14 [1,3,0,8,12,11,6,0,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375140 : Forces 13 101 14 [1,3,13,8,12,11,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375141 : Forces 13 101 14 [1,3,0,8,12,11,6,13,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step299420 : Forces 13 101 13 [1,3,0,8,12,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step375139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375142 : Forces 13 101 14 [1,3,0,8,0,11,6,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375143 : Forces 13 101 14 [1,3,13,8,0,11,6,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375144 : Forces 13 101 14 [1,3,0,8,13,11,6,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step299421 : Forces 13 101 13 [1,3,0,8,0,11,6,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step375142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375143⟩, True.intro⟩, step375144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207561 : Forces 13 101 12 [1,3,0,8,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step299418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299419⟩, True.intro⟩, step299420⟩, True.intro⟩, True.intro⟩, step299421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299422 : Forces 13 101 13 [1,3,0,8,0,0,6,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step299423 : Forces 13 101 13 [1,3,12,8,0,0,6,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375145 : Forces 13 101 14 [1,3,0,8,12,0,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375146 : Forces 13 101 14 [1,3,13,8,12,0,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375147 : Forces 13 101 14 [1,3,0,8,12,13,6,11,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step299424 : Forces 13 101 13 [1,3,0,8,12,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step375145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375146⟩, True.intro⟩, True.intro⟩, step375147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375148 : Forces 13 101 14 [1,3,0,8,0,12,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375149 : Forces 13 101 14 [1,3,13,8,0,12,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375150 : Forces 13 101 14 [1,3,0,8,13,12,6,11,10,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299425 : Forces 13 101 13 [1,3,0,8,0,12,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step375148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375149⟩, True.intro⟩, step375150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207562 : Forces 13 101 12 [1,3,0,8,0,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step299422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299423⟩, True.intro⟩, step299424⟩, step299425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131871 : Forces 13 101 11 [1,3,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step207558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207559⟩, True.intro⟩, step207560⟩, step207561⟩, True.intro⟩, step207562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72592 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131867⟩, True.intro⟩, step131868⟩, step131869⟩, True.intro⟩, step131870⟩, step131871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33658 : Forces 13 101 9 [1,3,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72587⟩, True.intro⟩, step72588⟩, step72589⟩, True.intro⟩, step72590⟩, step72591⟩, step72592⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
