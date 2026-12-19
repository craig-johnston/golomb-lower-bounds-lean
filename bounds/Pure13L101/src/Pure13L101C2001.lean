import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step162066 : Forces 13 101 11 [3,1,0,8,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step162067 : Forces 13 101 11 [3,1,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step247346 : Forces 13 101 12 [3,1,0,8,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247347 : Forces 13 101 12 [3,1,11,8,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step343701 : Forces 13 101 13 [3,1,0,8,6,10,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343702 : Forces 13 101 13 [3,1,12,8,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step401303 : Forces 13 101 14 [3,1,0,8,6,10,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401304 : Forces 13 101 14 [3,1,13,8,6,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step401305 : Forces 13 101 14 [3,1,0,8,6,10,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343703 : Forces 13 101 13 [3,1,0,8,6,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343704 : Forces 13 101 13 [3,1,0,8,6,10,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247348 : Forces 13 101 12 [3,1,0,8,6,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343703⟩, step343704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343705 : Forces 13 101 13 [3,1,0,8,6,10,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343706 : Forces 13 101 13 [3,1,12,8,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401306 : Forces 13 101 14 [3,1,0,8,6,10,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401307 : Forces 13 101 14 [3,1,13,8,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401308 : Forces 13 101 14 [3,1,0,8,6,10,9,12,11,13,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343707 : Forces 13 101 13 [3,1,0,8,6,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343708 : Forces 13 101 13 [3,1,0,8,6,10,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247349 : Forces 13 101 12 [3,1,0,8,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343707⟩, True.intro⟩, step343708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247350 : Forces 13 101 12 [3,1,0,8,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162068 : Forces 13 101 11 [3,1,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247348⟩, step247349⟩, step247350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247351 : Forces 13 101 12 [3,1,0,8,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247352 : Forces 13 101 12 [3,1,11,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step343709 : Forces 13 101 13 [3,1,0,8,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343710 : Forces 13 101 13 [3,1,12,8,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step401309 : Forces 13 101 14 [3,1,0,8,6,11,9,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401310 : Forces 13 101 14 [3,1,13,8,6,11,9,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step401311 : Forces 13 101 14 [3,1,0,8,6,11,9,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343711 : Forces 13 101 13 [3,1,0,8,6,11,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343712 : Forces 13 101 13 [3,1,0,8,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247353 : Forces 13 101 12 [3,1,0,8,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343711⟩, step343712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343713 : Forces 13 101 13 [3,1,0,8,6,0,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343714 : Forces 13 101 13 [3,1,12,8,6,0,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step343715 : Forces 13 101 13 [3,1,0,8,6,12,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343716 : Forces 13 101 13 [3,1,0,8,6,0,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247354 : Forces 13 101 12 [3,1,0,8,6,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343714⟩, True.intro⟩, True.intro⟩, step343715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343717 : Forces 13 101 13 [3,1,0,8,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343718 : Forces 13 101 13 [3,1,12,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343719 : Forces 13 101 13 [3,1,0,8,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401312 : Forces 13 101 14 [3,1,0,8,6,0,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401313 : Forces 13 101 14 [3,1,13,8,6,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step401314 : Forces 13 101 14 [3,1,0,8,6,13,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step343720 : Forces 13 101 13 [3,1,0,8,6,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step401312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401313⟩, True.intro⟩, True.intro⟩, step401314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247355 : Forces 13 101 12 [3,1,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343718⟩, True.intro⟩, True.intro⟩, step343719⟩, True.intro⟩, True.intro⟩, step343720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162069 : Forces 13 101 11 [3,1,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247352⟩, True.intro⟩, True.intro⟩, step247353⟩, True.intro⟩, True.intro⟩, step247354⟩, step247355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247356 : Forces 13 101 12 [3,1,0,8,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247357 : Forces 13 101 12 [3,1,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343721 : Forces 13 101 13 [3,1,0,8,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343722 : Forces 13 101 13 [3,1,12,8,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step401315 : Forces 13 101 14 [3,1,0,8,6,11,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401316 : Forces 13 101 14 [3,1,13,8,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step401317 : Forces 13 101 14 [3,1,0,8,6,11,9,12,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343723 : Forces 13 101 13 [3,1,0,8,6,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step401315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343724 : Forces 13 101 13 [3,1,0,8,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247358 : Forces 13 101 12 [3,1,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343723⟩, True.intro⟩, step343724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343725 : Forces 13 101 13 [3,1,0,8,6,0,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343726 : Forces 13 101 13 [3,1,12,8,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step343727 : Forces 13 101 13 [3,1,0,8,6,12,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401318 : Forces 13 101 14 [3,1,0,8,6,0,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401319 : Forces 13 101 14 [3,1,13,8,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401320 : Forces 13 101 14 [3,1,0,8,6,13,9,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step343728 : Forces 13 101 13 [3,1,0,8,6,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401319⟩, True.intro⟩, True.intro⟩, step401320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247359 : Forces 13 101 12 [3,1,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343726⟩, True.intro⟩, True.intro⟩, step343727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343729 : Forces 13 101 13 [3,1,0,8,6,0,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343730 : Forces 13 101 13 [3,1,12,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343731 : Forces 13 101 13 [3,1,0,8,6,12,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step343732 : Forces 13 101 13 [3,1,0,8,6,0,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247360 : Forces 13 101 12 [3,1,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343730⟩, True.intro⟩, True.intro⟩, step343731⟩, True.intro⟩, step343732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162070 : Forces 13 101 11 [3,1,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247357⟩, True.intro⟩, True.intro⟩, step247358⟩, True.intro⟩, step247359⟩, True.intro⟩, step247360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247361 : Forces 13 101 12 [3,1,0,8,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247362 : Forces 13 101 12 [3,1,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247363 : Forces 13 101 12 [3,1,0,8,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step343733 : Forces 13 101 13 [3,1,0,8,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343734 : Forces 13 101 13 [3,1,12,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step401321 : Forces 13 101 14 [3,1,0,8,6,12,9,11,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401322 : Forces 13 101 14 [3,1,13,8,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449083 : Forces 13 101 17 [3,1,0,8,6,12,9,11,13,10,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449084 : Forces 13 101 17 [3,1,16,8,6,12,9,11,13,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444006 : Forces 13 101 16 [3,1,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step449083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431040 : Forces 13 101 15 [3,1,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine advance 9 11 ?_ step444006
  decide +kernel

theorem step401323 : Forces 13 101 14 [3,1,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine advance 3 5 ?_ step431040
  decide +kernel

theorem step343735 : Forces 13 101 13 [3,1,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step401321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401324 : Forces 13 101 14 [3,1,0,8,6,0,9,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401325 : Forces 13 101 14 [3,1,13,8,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401326 : Forces 13 101 14 [3,1,0,8,6,13,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343736 : Forces 13 101 13 [3,1,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step401324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401325⟩, True.intro⟩, True.intro⟩, step401326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247364 : Forces 13 101 12 [3,1,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step343733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343734⟩, True.intro⟩, True.intro⟩, step343735⟩, True.intro⟩, True.intro⟩, step343736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343737 : Forces 13 101 13 [3,1,0,8,6,0,9,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343738 : Forces 13 101 13 [3,1,12,8,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step343739 : Forces 13 101 13 [3,1,0,8,6,12,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343740 : Forces 13 101 13 [3,1,0,8,6,0,9,12,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247365 : Forces 13 101 12 [3,1,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step343737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343738⟩, True.intro⟩, True.intro⟩, step343739⟩, True.intro⟩, step343740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162071 : Forces 13 101 11 [3,1,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step247361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247362⟩, True.intro⟩, True.intro⟩, step247363⟩, True.intro⟩, step247364⟩, step247365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96902 : Forces 13 101 10 [3,1,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162067⟩, True.intro⟩, True.intro⟩, step162068⟩, True.intro⟩, step162069⟩, step162070⟩, step162071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162072 : Forces 13 101 11 [3,1,0,8,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step162073 : Forces 13 101 11 [3,1,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step247366 : Forces 13 101 12 [3,1,0,8,6,10,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247367 : Forces 13 101 12 [3,1,11,8,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step343741 : Forces 13 101 13 [3,1,0,8,6,10,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343742 : Forces 13 101 13 [3,1,12,8,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step343743 : Forces 13 101 13 [3,1,0,8,6,10,11,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401327 : Forces 13 101 14 [3,1,0,8,6,10,11,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401328 : Forces 13 101 14 [3,1,13,8,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401329 : Forces 13 101 14 [3,1,0,8,6,10,11,9,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step343744 : Forces 13 101 13 [3,1,0,8,6,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step401327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247368 : Forces 13 101 12 [3,1,0,8,6,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343743⟩, step343744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343745 : Forces 13 101 13 [3,1,0,8,6,10,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343746 : Forces 13 101 13 [3,1,12,8,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step401330 : Forces 13 101 14 [3,1,0,8,6,10,12,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401331 : Forces 13 101 14 [3,1,13,8,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401332 : Forces 13 101 14 [3,1,0,8,6,10,12,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343747 : Forces 13 101 13 [3,1,0,8,6,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step401330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401333 : Forces 13 101 14 [3,1,0,8,6,10,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401334 : Forces 13 101 14 [3,1,13,8,6,10,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401335 : Forces 13 101 14 [3,1,0,8,6,10,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343748 : Forces 13 101 13 [3,1,0,8,6,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247369 : Forces 13 101 12 [3,1,0,8,6,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343747⟩, True.intro⟩, True.intro⟩, step343748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247370 : Forces 13 101 12 [3,1,0,8,6,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162074 : Forces 13 101 11 [3,1,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247368⟩, True.intro⟩, step247369⟩, step247370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247371 : Forces 13 101 12 [3,1,0,8,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247372 : Forces 13 101 12 [3,1,11,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step343749 : Forces 13 101 13 [3,1,0,8,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343750 : Forces 13 101 13 [3,1,12,8,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step343751 : Forces 13 101 13 [3,1,0,8,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343752 : Forces 13 101 13 [3,1,0,8,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247373 : Forces 13 101 12 [3,1,0,8,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343751⟩, step343752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343753 : Forces 13 101 13 [3,1,0,8,6,0,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343754 : Forces 13 101 13 [3,1,12,8,6,0,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step401336 : Forces 13 101 14 [3,1,0,8,6,12,10,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401337 : Forces 13 101 14 [3,1,13,8,6,12,10,9,11,0,5,2] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step401338 : Forces 13 101 14 [3,1,0,8,6,12,10,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343755 : Forces 13 101 13 [3,1,0,8,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step401336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343756 : Forces 13 101 13 [3,1,0,8,6,0,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247374 : Forces 13 101 12 [3,1,0,8,6,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343754⟩, True.intro⟩, True.intro⟩, step343755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343757 : Forces 13 101 13 [3,1,0,8,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343758 : Forces 13 101 13 [3,1,12,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343759 : Forces 13 101 13 [3,1,0,8,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401339 : Forces 13 101 14 [3,1,0,8,6,0,10,9,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401340 : Forces 13 101 14 [3,1,13,8,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step401341 : Forces 13 101 14 [3,1,0,8,6,13,10,9,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343760 : Forces 13 101 13 [3,1,0,8,6,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step401339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401340⟩, True.intro⟩, True.intro⟩, step401341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247375 : Forces 13 101 12 [3,1,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step343757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343758⟩, True.intro⟩, True.intro⟩, step343759⟩, True.intro⟩, True.intro⟩, step343760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162075 : Forces 13 101 11 [3,1,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247372⟩, True.intro⟩, True.intro⟩, step247373⟩, True.intro⟩, True.intro⟩, step247374⟩, step247375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247376 : Forces 13 101 12 [3,1,0,8,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247377 : Forces 13 101 12 [3,1,11,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step343761 : Forces 13 101 13 [3,1,0,8,6,11,0,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343762 : Forces 13 101 13 [3,1,12,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401342 : Forces 13 101 14 [3,1,0,8,6,11,12,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401343 : Forces 13 101 14 [3,1,13,8,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step401344 : Forces 13 101 14 [3,1,0,8,6,11,12,9,10,13,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343763 : Forces 13 101 13 [3,1,0,8,6,11,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step401342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343764 : Forces 13 101 13 [3,1,0,8,6,11,0,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247378 : Forces 13 101 12 [3,1,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step343761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343763⟩, True.intro⟩, True.intro⟩, step343764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343765 : Forces 13 101 13 [3,1,0,8,6,0,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343766 : Forces 13 101 13 [3,1,12,8,6,0,11,9,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step401345 : Forces 13 101 14 [3,1,0,8,6,12,11,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401346 : Forces 13 101 14 [3,1,13,8,6,12,11,9,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step401347 : Forces 13 101 14 [3,1,0,8,6,12,11,9,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343767 : Forces 13 101 13 [3,1,0,8,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step401345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343768 : Forces 13 101 13 [3,1,0,8,6,0,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247379 : Forces 13 101 12 [3,1,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step343765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343766⟩, True.intro⟩, True.intro⟩, step343767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343769 : Forces 13 101 13 [3,1,0,8,6,0,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343770 : Forces 13 101 13 [3,1,12,8,6,0,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343771 : Forces 13 101 13 [3,1,0,8,6,12,0,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step343772 : Forces 13 101 13 [3,1,0,8,6,0,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247380 : Forces 13 101 12 [3,1,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343770⟩, True.intro⟩, True.intro⟩, step343771⟩, step343772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162076 : Forces 13 101 11 [3,1,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247377⟩, True.intro⟩, True.intro⟩, step247378⟩, step247379⟩, True.intro⟩, True.intro⟩, step247380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247381 : Forces 13 101 12 [3,1,0,8,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step247382 : Forces 13 101 12 [3,1,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247383 : Forces 13 101 12 [3,1,0,8,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step343773 : Forces 13 101 13 [3,1,0,8,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343774 : Forces 13 101 13 [3,1,12,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step401348 : Forces 13 101 14 [3,1,0,8,6,12,11,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401349 : Forces 13 101 14 [3,1,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401350 : Forces 13 101 14 [3,1,0,8,6,12,11,9,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343775 : Forces 13 101 13 [3,1,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step401348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401351 : Forces 13 101 14 [3,1,0,8,6,0,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401352 : Forces 13 101 14 [3,1,13,8,6,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401353 : Forces 13 101 14 [3,1,0,8,6,13,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343776 : Forces 13 101 13 [3,1,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401352⟩, True.intro⟩, True.intro⟩, step401353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247384 : Forces 13 101 12 [3,1,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step343773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343774⟩, True.intro⟩, True.intro⟩, step343775⟩, True.intro⟩, True.intro⟩, step343776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343777 : Forces 13 101 13 [3,1,0,8,6,0,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343778 : Forces 13 101 13 [3,1,12,8,6,0,0,9,11,10,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step343779 : Forces 13 101 13 [3,1,0,8,6,12,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343780 : Forces 13 101 13 [3,1,0,8,6,0,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247385 : Forces 13 101 12 [3,1,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step343777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343778⟩, True.intro⟩, True.intro⟩, step343779⟩, step343780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162077 : Forces 13 101 11 [3,1,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step247381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247382⟩, True.intro⟩, True.intro⟩, step247383⟩, step247384⟩, True.intro⟩, step247385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96903 : Forces 13 101 10 [3,1,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162073⟩, True.intro⟩, True.intro⟩, step162074⟩, step162075⟩, True.intro⟩, step162076⟩, step162077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162078 : Forces 13 101 11 [3,1,0,8,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step162079 : Forces 13 101 11 [3,1,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step247386 : Forces 13 101 12 [3,1,0,8,6,10,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247387 : Forces 13 101 12 [3,1,11,8,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step343781 : Forces 13 101 13 [3,1,0,8,6,10,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343782 : Forces 13 101 13 [3,1,12,8,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step343783 : Forces 13 101 13 [3,1,0,8,6,10,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343784 : Forces 13 101 13 [3,1,0,8,6,10,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step247388 : Forces 13 101 12 [3,1,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343783⟩, True.intro⟩, step343784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343785 : Forces 13 101 13 [3,1,0,8,6,10,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343786 : Forces 13 101 13 [3,1,12,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step401354 : Forces 13 101 14 [3,1,0,8,6,10,12,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401355 : Forces 13 101 14 [3,1,13,8,6,10,12,11,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step401356 : Forces 13 101 14 [3,1,0,8,6,10,12,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343787 : Forces 13 101 13 [3,1,0,8,6,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step401354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401357 : Forces 13 101 14 [3,1,0,8,6,10,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401358 : Forces 13 101 14 [3,1,13,8,6,10,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401359 : Forces 13 101 14 [3,1,0,8,6,10,13,11,9,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step343788 : Forces 13 101 13 [3,1,0,8,6,10,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247389 : Forces 13 101 12 [3,1,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343787⟩, True.intro⟩, True.intro⟩, step343788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247390 : Forces 13 101 12 [3,1,0,8,6,10,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162080 : Forces 13 101 11 [3,1,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247388⟩, step247389⟩, True.intro⟩, step247390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247391 : Forces 13 101 12 [3,1,0,8,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247392 : Forces 13 101 12 [3,1,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343789 : Forces 13 101 13 [3,1,0,8,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343790 : Forces 13 101 13 [3,1,12,8,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step343791 : Forces 13 101 13 [3,1,0,8,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343792 : Forces 13 101 13 [3,1,0,8,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247393 : Forces 13 101 12 [3,1,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343791⟩, True.intro⟩, step343792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343793 : Forces 13 101 13 [3,1,0,8,6,0,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343794 : Forces 13 101 13 [3,1,12,8,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step401360 : Forces 13 101 14 [3,1,0,8,6,12,10,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401361 : Forces 13 101 14 [3,1,13,8,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401362 : Forces 13 101 14 [3,1,0,8,6,12,10,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343795 : Forces 13 101 13 [3,1,0,8,6,12,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step401360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343796 : Forces 13 101 13 [3,1,0,8,6,0,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247394 : Forces 13 101 12 [3,1,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343794⟩, True.intro⟩, True.intro⟩, step343795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343797 : Forces 13 101 13 [3,1,0,8,6,0,10,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343798 : Forces 13 101 13 [3,1,12,8,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343799 : Forces 13 101 13 [3,1,0,8,6,12,10,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401363 : Forces 13 101 14 [3,1,0,8,6,0,10,12,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401364 : Forces 13 101 14 [3,1,13,8,6,0,10,12,9,11,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step401365 : Forces 13 101 14 [3,1,0,8,6,13,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step343800 : Forces 13 101 13 [3,1,0,8,6,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step401363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401364⟩, True.intro⟩, True.intro⟩, step401365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247395 : Forces 13 101 12 [3,1,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step343797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343798⟩, True.intro⟩, True.intro⟩, step343799⟩, True.intro⟩, step343800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162081 : Forces 13 101 11 [3,1,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247392⟩, True.intro⟩, True.intro⟩, step247393⟩, True.intro⟩, step247394⟩, True.intro⟩, step247395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247396 : Forces 13 101 12 [3,1,0,8,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247397 : Forces 13 101 12 [3,1,11,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step343801 : Forces 13 101 13 [3,1,0,8,6,11,0,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343802 : Forces 13 101 13 [3,1,12,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401366 : Forces 13 101 14 [3,1,0,8,6,11,12,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401367 : Forces 13 101 14 [3,1,13,8,6,11,12,10,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step401368 : Forces 13 101 14 [3,1,0,8,6,11,12,10,9,13,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step343803 : Forces 13 101 13 [3,1,0,8,6,11,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343804 : Forces 13 101 13 [3,1,0,8,6,11,0,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247398 : Forces 13 101 12 [3,1,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step343801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343803⟩, True.intro⟩, True.intro⟩, step343804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343805 : Forces 13 101 13 [3,1,0,8,6,0,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343806 : Forces 13 101 13 [3,1,12,8,6,0,11,10,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step401369 : Forces 13 101 14 [3,1,0,8,6,12,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401370 : Forces 13 101 14 [3,1,13,8,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401371 : Forces 13 101 14 [3,1,0,8,6,12,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step343807 : Forces 13 101 13 [3,1,0,8,6,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343808 : Forces 13 101 13 [3,1,0,8,6,0,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247399 : Forces 13 101 12 [3,1,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step343805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343806⟩, True.intro⟩, True.intro⟩, step343807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343809 : Forces 13 101 13 [3,1,0,8,6,0,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343810 : Forces 13 101 13 [3,1,12,8,6,0,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343811 : Forces 13 101 13 [3,1,0,8,6,12,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401372 : Forces 13 101 14 [3,1,0,8,6,0,12,10,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401373 : Forces 13 101 14 [3,1,13,8,6,0,12,10,9,11,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step401374 : Forces 13 101 14 [3,1,0,8,6,13,12,10,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step343812 : Forces 13 101 13 [3,1,0,8,6,0,12,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step401372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401373⟩, True.intro⟩, True.intro⟩, step401374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247400 : Forces 13 101 12 [3,1,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step343809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343810⟩, True.intro⟩, True.intro⟩, step343811⟩, step343812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162082 : Forces 13 101 11 [3,1,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247397⟩, True.intro⟩, True.intro⟩, step247398⟩, step247399⟩, True.intro⟩, True.intro⟩, step247400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247401 : Forces 13 101 12 [3,1,0,8,6,0,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step247402 : Forces 13 101 12 [3,1,11,8,6,0,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247403 : Forces 13 101 12 [3,1,0,8,6,11,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step343813 : Forces 13 101 13 [3,1,0,8,6,0,11,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343814 : Forces 13 101 13 [3,1,12,8,6,0,11,0,9,10,5,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step343815 : Forces 13 101 13 [3,1,0,8,6,12,11,0,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401375 : Forces 13 101 14 [3,1,0,8,6,0,11,12,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401376 : Forces 13 101 14 [3,1,13,8,6,0,11,12,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401377 : Forces 13 101 14 [3,1,0,8,6,13,11,12,9,10,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step343816 : Forces 13 101 13 [3,1,0,8,6,0,11,12,9,10,5,2] [] Required := by
  refine splitGap ?_ step401375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401376⟩, True.intro⟩, True.intro⟩, step401377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247404 : Forces 13 101 12 [3,1,0,8,6,0,11,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step343813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343814⟩, True.intro⟩, True.intro⟩, step343815⟩, True.intro⟩, step343816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343817 : Forces 13 101 13 [3,1,0,8,6,0,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343818 : Forces 13 101 13 [3,1,12,8,6,0,0,11,9,10,5,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step343819 : Forces 13 101 13 [3,1,0,8,6,12,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401378 : Forces 13 101 14 [3,1,0,8,6,0,12,11,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401379 : Forces 13 101 14 [3,1,13,8,6,0,12,11,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401380 : Forces 13 101 14 [3,1,0,8,6,13,12,11,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step343820 : Forces 13 101 13 [3,1,0,8,6,0,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step401378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401379⟩, True.intro⟩, True.intro⟩, step401380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247405 : Forces 13 101 12 [3,1,0,8,6,0,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step343817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343818⟩, True.intro⟩, True.intro⟩, step343819⟩, step343820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162083 : Forces 13 101 11 [3,1,0,8,6,0,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247402⟩, True.intro⟩, True.intro⟩, step247403⟩, step247404⟩, step247405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96904 : Forces 13 101 10 [3,1,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162079⟩, True.intro⟩, True.intro⟩, step162080⟩, step162081⟩, step162082⟩, True.intro⟩, step162083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96905 : Forces 13 101 10 [3,1,0,8,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

end Pure13L101
