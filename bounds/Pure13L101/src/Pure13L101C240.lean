import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25319 : Forces 13 101 9 [1,4,0,2,0,0,7,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25320 : Forces 13 101 9 [1,4,8,2,0,0,7,0,0,0,6,3] [] Required := by
  refine priced 10001 [(833,p 0x19653250722398a14a40a51852882942),(834,p 0x6534c841c78e62852902946),(2500,p 0x154c8420318c),(833,p 0x264210)] ?_
  decide +kernel

theorem step25321 : Forces 13 101 9 [1,4,0,2,8,0,7,0,0,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44731439882c518828c2),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step107931 : Forces 13 101 11 [1,4,0,2,0,8,7,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107932 : Forces 13 101 11 [1,4,10,2,0,8,7,0,0,0,6,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step107933 : Forces 13 101 11 [1,4,0,2,10,8,7,0,0,0,6,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step174199 : Forces 13 101 12 [1,4,0,2,0,8,7,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174200 : Forces 13 101 12 [1,4,11,2,0,8,7,10,0,0,6,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step262420 : Forces 13 101 13 [1,4,0,2,11,8,7,10,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262421 : Forces 13 101 13 [1,4,12,2,11,8,7,10,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262422 : Forces 13 101 13 [1,4,0,2,11,8,7,10,12,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262423 : Forces 13 101 13 [1,4,0,2,11,8,7,10,0,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step174201 : Forces 13 101 12 [1,4,0,2,11,8,7,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step262420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262422⟩, step262423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262424 : Forces 13 101 13 [1,4,0,2,0,8,7,10,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262425 : Forces 13 101 13 [1,4,12,2,0,8,7,10,11,0,6,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262426 : Forces 13 101 13 [1,4,0,2,12,8,7,10,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262427 : Forces 13 101 13 [1,4,0,2,0,8,7,10,11,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step174202 : Forces 13 101 12 [1,4,0,2,0,8,7,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step262424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262425⟩, True.intro⟩, step262426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174203 : Forces 13 101 12 [1,4,0,2,0,8,7,10,0,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107934 : Forces 13 101 11 [1,4,0,2,0,8,7,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step174199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174200⟩, True.intro⟩, step174201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174202⟩, step174203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174204 : Forces 13 101 12 [1,4,0,2,0,8,7,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174205 : Forces 13 101 12 [1,4,11,2,0,8,7,0,10,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step262428 : Forces 13 101 13 [1,4,0,2,11,8,7,0,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262429 : Forces 13 101 13 [1,4,12,2,11,8,7,0,10,0,6,3] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step262430 : Forces 13 101 13 [1,4,0,2,11,8,7,12,10,0,6,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step262431 : Forces 13 101 13 [1,4,0,2,11,8,7,0,10,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step174206 : Forces 13 101 12 [1,4,0,2,11,8,7,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step262428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262430⟩, True.intro⟩, step262431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262432 : Forces 13 101 13 [1,4,0,2,0,8,7,11,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262433 : Forces 13 101 13 [1,4,12,2,0,8,7,11,10,0,6,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262434 : Forces 13 101 13 [1,4,0,2,12,8,7,11,10,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262435 : Forces 13 101 13 [1,4,0,2,0,8,7,11,10,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step174207 : Forces 13 101 12 [1,4,0,2,0,8,7,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step262432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262433⟩, True.intro⟩, step262434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262436 : Forces 13 101 13 [1,4,0,2,0,8,7,0,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262437 : Forces 13 101 13 [1,4,12,2,0,8,7,0,10,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262438 : Forces 13 101 13 [1,4,0,2,12,8,7,0,10,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step262439 : Forces 13 101 13 [1,4,0,2,0,8,7,12,10,11,6,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174208 : Forces 13 101 12 [1,4,0,2,0,8,7,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step262436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262437⟩, True.intro⟩, step262438⟩, True.intro⟩, True.intro⟩, step262439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107935 : Forces 13 101 11 [1,4,0,2,0,8,7,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step174204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174205⟩, True.intro⟩, step174206⟩, True.intro⟩, True.intro⟩, step174207⟩, True.intro⟩, step174208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174209 : Forces 13 101 12 [1,4,0,2,0,8,7,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174210 : Forces 13 101 12 [1,4,11,2,0,8,7,0,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174211 : Forces 13 101 12 [1,4,0,2,11,8,7,0,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step262440 : Forces 13 101 13 [1,4,0,2,0,8,7,11,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262441 : Forces 13 101 13 [1,4,12,2,0,8,7,11,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step353118 : Forces 13 101 14 [1,4,0,2,12,8,7,11,0,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353119 : Forces 13 101 14 [1,4,13,2,12,8,7,11,0,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step353120 : Forces 13 101 14 [1,4,0,2,12,8,7,11,13,10,6,3] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step262442 : Forces 13 101 13 [1,4,0,2,12,8,7,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step353118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353121 : Forces 13 101 14 [1,4,0,2,0,8,7,11,12,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353122 : Forces 13 101 14 [1,4,13,2,0,8,7,11,12,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step353123 : Forces 13 101 14 [1,4,0,2,13,8,7,11,12,10,6,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step262443 : Forces 13 101 13 [1,4,0,2,0,8,7,11,12,10,6,3] [] Required := by
  refine splitGap ?_ step353121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353122⟩, True.intro⟩, step353123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174212 : Forces 13 101 12 [1,4,0,2,0,8,7,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step262440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262441⟩, True.intro⟩, step262442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262444 : Forces 13 101 13 [1,4,0,2,0,8,7,0,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262445 : Forces 13 101 13 [1,4,12,2,0,8,7,0,11,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262446 : Forces 13 101 13 [1,4,0,2,12,8,7,0,11,10,6,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step262447 : Forces 13 101 13 [1,4,0,2,0,8,7,12,11,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174213 : Forces 13 101 12 [1,4,0,2,0,8,7,0,11,10,6,3] [] Required := by
  refine splitGap ?_ step262444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262445⟩, True.intro⟩, step262446⟩, True.intro⟩, True.intro⟩, step262447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107936 : Forces 13 101 11 [1,4,0,2,0,8,7,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step174209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174210⟩, True.intro⟩, step174211⟩, True.intro⟩, True.intro⟩, step174212⟩, step174213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56086 : Forces 13 101 10 [1,4,0,2,0,8,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step107931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107932⟩, True.intro⟩, step107933⟩, True.intro⟩, True.intro⟩, step107934⟩, step107935⟩, step107936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25322 : Forces 13 101 9 [1,4,0,2,0,8,7,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56086
  decide +kernel

theorem step107937 : Forces 13 101 11 [1,4,0,2,0,0,7,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107938 : Forces 13 101 11 [1,4,10,2,0,0,7,8,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step174214 : Forces 13 101 12 [1,4,0,2,10,0,7,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174215 : Forces 13 101 12 [1,4,11,2,10,0,7,8,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step174216 : Forces 13 101 12 [1,4,0,2,10,11,7,8,0,0,6,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174217 : Forces 13 101 12 [1,4,0,2,10,0,7,8,11,0,6,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step353124 : Forces 13 101 14 [1,4,0,2,10,0,7,8,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353125 : Forces 13 101 14 [1,4,13,2,10,0,7,8,0,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step353126 : Forces 13 101 14 [1,4,0,2,10,13,7,8,0,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353127 : Forces 13 101 14 [1,4,0,2,10,0,7,8,13,11,6,3] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step262448 : Forces 13 101 13 [1,4,0,2,10,0,7,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step353124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353125⟩, True.intro⟩, True.intro⟩, step353126⟩, True.intro⟩, True.intro⟩, step353127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174218 : Forces 13 101 12 [1,4,0,2,10,0,7,8,0,11,6,3] [] Required := by
  refine advance 3 5 ?_ step262448
  decide +kernel

theorem step107939 : Forces 13 101 11 [1,4,0,2,10,0,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step174214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174215⟩, True.intro⟩, True.intro⟩, step174216⟩, True.intro⟩, True.intro⟩, step174217⟩, step174218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174219 : Forces 13 101 12 [1,4,0,2,0,10,7,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174220 : Forces 13 101 12 [1,4,11,2,0,10,7,8,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step262449 : Forces 13 101 13 [1,4,0,2,11,10,7,8,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262450 : Forces 13 101 13 [1,4,12,2,11,10,7,8,0,0,6,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step262451 : Forces 13 101 13 [1,4,0,2,11,10,7,8,12,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262452 : Forces 13 101 13 [1,4,0,2,11,10,7,8,0,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step174221 : Forces 13 101 12 [1,4,0,2,11,10,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step262449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262451⟩, step262452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262453 : Forces 13 101 13 [1,4,0,2,0,10,7,8,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262454 : Forces 13 101 13 [1,4,12,2,0,10,7,8,11,0,6,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262455 : Forces 13 101 13 [1,4,0,2,12,10,7,8,11,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step353128 : Forces 13 101 14 [1,4,0,2,0,10,7,8,11,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353129 : Forces 13 101 14 [1,4,13,2,0,10,7,8,11,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step353130 : Forces 13 101 14 [1,4,0,2,13,10,7,8,11,12,6,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step262456 : Forces 13 101 13 [1,4,0,2,0,10,7,8,11,12,6,3] [] Required := by
  refine splitGap ?_ step353128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353129⟩, True.intro⟩, step353130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174222 : Forces 13 101 12 [1,4,0,2,0,10,7,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step262453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262454⟩, True.intro⟩, step262455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174223 : Forces 13 101 12 [1,4,0,2,0,10,7,8,0,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107940 : Forces 13 101 11 [1,4,0,2,0,10,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step174219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174220⟩, True.intro⟩, step174221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174222⟩, step174223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174224 : Forces 13 101 12 [1,4,0,2,0,0,7,8,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174225 : Forces 13 101 12 [1,4,11,2,0,0,7,8,10,0,6,3] [] Required := by
  refine collision 0 4 7 9 18 ?_
  decide +kernel

theorem step174226 : Forces 13 101 12 [1,4,0,2,11,0,7,8,10,0,6,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step174227 : Forces 13 101 12 [1,4,0,2,0,11,7,8,10,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step174228 : Forces 13 101 12 [1,4,0,2,0,0,7,8,10,11,6,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step107941 : Forces 13 101 11 [1,4,0,2,0,0,7,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step174224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174225⟩, True.intro⟩, step174226⟩, step174227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174229 : Forces 13 101 12 [1,4,0,2,0,0,7,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174230 : Forces 13 101 12 [1,4,11,2,0,0,7,8,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262457 : Forces 13 101 13 [1,4,0,2,11,0,7,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262458 : Forces 13 101 13 [1,4,12,2,11,0,7,8,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262459 : Forces 13 101 13 [1,4,0,2,11,12,7,8,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step262460 : Forces 13 101 13 [1,4,0,2,11,0,7,8,12,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step174231 : Forces 13 101 12 [1,4,0,2,11,0,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step262457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262458⟩, True.intro⟩, True.intro⟩, step262459⟩, True.intro⟩, True.intro⟩, step262460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262461 : Forces 13 101 13 [1,4,0,2,0,11,7,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262462 : Forces 13 101 13 [1,4,12,2,0,11,7,8,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step353131 : Forces 13 101 14 [1,4,0,2,12,11,7,8,0,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353132 : Forces 13 101 14 [1,4,13,2,12,11,7,8,0,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step353133 : Forces 13 101 14 [1,4,0,2,12,11,7,8,13,10,6,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step262463 : Forces 13 101 13 [1,4,0,2,12,11,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step353131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353134 : Forces 13 101 14 [1,4,0,2,0,11,7,8,12,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353135 : Forces 13 101 14 [1,4,13,2,0,11,7,8,12,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step353136 : Forces 13 101 14 [1,4,0,2,13,11,7,8,12,10,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step262464 : Forces 13 101 13 [1,4,0,2,0,11,7,8,12,10,6,3] [] Required := by
  refine splitGap ?_ step353134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353135⟩, True.intro⟩, step353136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174232 : Forces 13 101 12 [1,4,0,2,0,11,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step262461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262462⟩, True.intro⟩, step262463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174233 : Forces 13 101 12 [1,4,0,2,0,0,7,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107942 : Forces 13 101 11 [1,4,0,2,0,0,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step174229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174230⟩, True.intro⟩, step174231⟩, step174232⟩, True.intro⟩, True.intro⟩, step174233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56087 : Forces 13 101 10 [1,4,0,2,0,0,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step107937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107938⟩, True.intro⟩, step107939⟩, step107940⟩, True.intro⟩, True.intro⟩, step107941⟩, step107942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25323 : Forces 13 101 9 [1,4,0,2,0,0,7,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56087
  decide +kernel

theorem step107943 : Forces 13 101 11 [1,4,0,2,0,0,7,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107944 : Forces 13 101 11 [1,4,10,2,0,0,7,0,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step174234 : Forces 13 101 12 [1,4,0,2,10,0,7,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174235 : Forces 13 101 12 [1,4,11,2,10,0,7,0,8,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353137 : Forces 13 101 14 [1,4,0,2,10,11,7,0,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353138 : Forces 13 101 14 [1,4,13,2,10,11,7,0,8,0,6,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step353139 : Forces 13 101 14 [1,4,0,2,10,11,7,13,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step353140 : Forces 13 101 14 [1,4,0,2,10,11,7,0,8,13,6,3] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step262465 : Forces 13 101 13 [1,4,0,2,10,11,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step353137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353139⟩, True.intro⟩, step353140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174236 : Forces 13 101 12 [1,4,0,2,10,11,7,0,8,0,6,3] [] Required := by
  refine advance 3 5 ?_ step262465
  decide +kernel

theorem step174237 : Forces 13 101 12 [1,4,0,2,10,0,7,11,8,0,6,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step353141 : Forces 13 101 14 [1,4,0,2,10,0,7,0,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353142 : Forces 13 101 14 [1,4,13,2,10,0,7,0,8,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step353143 : Forces 13 101 14 [1,4,0,2,10,13,7,0,8,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353144 : Forces 13 101 14 [1,4,0,2,10,0,7,13,8,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step262466 : Forces 13 101 13 [1,4,0,2,10,0,7,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step353141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353142⟩, True.intro⟩, True.intro⟩, step353143⟩, True.intro⟩, step353144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174238 : Forces 13 101 12 [1,4,0,2,10,0,7,0,8,11,6,3] [] Required := by
  refine advance 3 5 ?_ step262466
  decide +kernel

theorem step107945 : Forces 13 101 11 [1,4,0,2,10,0,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step174234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174235⟩, True.intro⟩, True.intro⟩, step174236⟩, True.intro⟩, step174237⟩, True.intro⟩, step174238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174239 : Forces 13 101 12 [1,4,0,2,0,10,7,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174240 : Forces 13 101 12 [1,4,11,2,0,10,7,0,8,0,6,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step262467 : Forces 13 101 13 [1,4,0,2,11,10,7,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262468 : Forces 13 101 13 [1,4,12,2,11,10,7,0,8,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step405934 : Forces 13 101 15 [1,4,0,2,11,10,7,12,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405935 : Forces 13 101 15 [1,4,14,2,11,10,7,12,8,0,6,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step405936 : Forces 13 101 15 [1,4,0,2,11,10,7,12,8,14,6,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step353145 : Forces 13 101 14 [1,4,0,2,11,10,7,12,8,0,6,3] [] Required := by
  refine splitGap ?_ step405934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262469 : Forces 13 101 13 [1,4,0,2,11,10,7,12,8,0,6,3] [] Required := by
  refine advance 3 5 ?_ step353145
  decide +kernel

theorem step262470 : Forces 13 101 13 [1,4,0,2,11,10,7,0,8,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step174241 : Forces 13 101 12 [1,4,0,2,11,10,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step262467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262469⟩, True.intro⟩, step262470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262471 : Forces 13 101 13 [1,4,0,2,0,10,7,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262472 : Forces 13 101 13 [1,4,12,2,0,10,7,11,8,0,6,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step353146 : Forces 13 101 14 [1,4,0,2,12,10,7,11,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353147 : Forces 13 101 14 [1,4,13,2,12,10,7,11,8,0,6,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step353148 : Forces 13 101 14 [1,4,0,2,12,10,7,11,8,13,6,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step262473 : Forces 13 101 13 [1,4,0,2,12,10,7,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step353146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262474 : Forces 13 101 13 [1,4,0,2,0,10,7,11,8,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step174242 : Forces 13 101 12 [1,4,0,2,0,10,7,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step262471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262472⟩, True.intro⟩, step262473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174243 : Forces 13 101 12 [1,4,0,2,0,10,7,0,8,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107946 : Forces 13 101 11 [1,4,0,2,0,10,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step174239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174240⟩, True.intro⟩, step174241⟩, True.intro⟩, True.intro⟩, step174242⟩, True.intro⟩, step174243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174244 : Forces 13 101 12 [1,4,0,2,0,0,7,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174245 : Forces 13 101 12 [1,4,11,2,0,0,7,10,8,0,6,3] [] Required := by
  refine collision 0 4 7 9 18 ?_
  decide +kernel

theorem step262475 : Forces 13 101 13 [1,4,0,2,11,0,7,10,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step262476 : Forces 13 101 13 [1,4,12,2,11,0,7,10,8,0,6,3] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step262477 : Forces 13 101 13 [1,4,0,2,11,12,7,10,8,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step262478 : Forces 13 101 13 [1,4,0,2,11,0,7,10,8,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step174246 : Forces 13 101 12 [1,4,0,2,11,0,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step262475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262476⟩, True.intro⟩, True.intro⟩, step262477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174247 : Forces 13 101 12 [1,4,0,2,0,11,7,10,8,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step174248 : Forces 13 101 12 [1,4,0,2,0,0,7,10,8,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107947 : Forces 13 101 11 [1,4,0,2,0,0,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step174244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174245⟩, True.intro⟩, step174246⟩, step174247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174249 : Forces 13 101 12 [1,4,0,2,0,0,7,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174250 : Forces 13 101 12 [1,4,11,2,0,0,7,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262479 : Forces 13 101 13 [1,4,0,2,11,0,7,0,8,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step262480 : Forces 13 101 13 [1,4,12,2,11,0,7,0,8,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262481 : Forces 13 101 13 [1,4,0,2,11,12,7,0,8,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step262482 : Forces 13 101 13 [1,4,0,2,11,0,7,12,8,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174251 : Forces 13 101 12 [1,4,0,2,11,0,7,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step262479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262480⟩, True.intro⟩, True.intro⟩, step262481⟩, True.intro⟩, step262482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174252 : Forces 13 101 12 [1,4,0,2,0,11,7,0,8,10,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step174253 : Forces 13 101 12 [1,4,0,2,0,0,7,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107948 : Forces 13 101 11 [1,4,0,2,0,0,7,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step174249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174250⟩, True.intro⟩, step174251⟩, step174252⟩, True.intro⟩, step174253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56088 : Forces 13 101 10 [1,4,0,2,0,0,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step107943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107944⟩, True.intro⟩, step107945⟩, step107946⟩, True.intro⟩, step107947⟩, True.intro⟩, step107948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25324 : Forces 13 101 9 [1,4,0,2,0,0,7,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56088
  decide +kernel

theorem step107949 : Forces 13 101 11 [1,4,0,2,0,0,7,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107950 : Forces 13 101 11 [1,4,10,2,0,0,7,0,0,8,6,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step174254 : Forces 13 101 12 [1,4,0,2,10,0,7,0,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174255 : Forces 13 101 12 [1,4,11,2,10,0,7,0,0,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step174256 : Forces 13 101 12 [1,4,0,2,10,11,7,0,0,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210),(1,p 0x4210)] ?_
  decide +kernel

theorem step353149 : Forces 13 101 14 [1,4,0,2,10,0,7,11,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353150 : Forces 13 101 14 [1,4,13,2,10,0,7,11,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433005 : Forces 13 101 16 [1,4,0,2,10,13,7,11,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433006 : Forces 13 101 16 [1,4,15,2,10,13,7,11,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step433007 : Forces 13 101 16 [1,4,0,2,10,13,7,11,15,8,6,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step405937 : Forces 13 101 15 [1,4,0,2,10,13,7,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step433005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353151 : Forces 13 101 14 [1,4,0,2,10,13,7,11,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405937
  decide +kernel

theorem step353152 : Forces 13 101 14 [1,4,0,2,10,0,7,11,13,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step262483 : Forces 13 101 13 [1,4,0,2,10,0,7,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step353149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353150⟩, True.intro⟩, True.intro⟩, step353151⟩, True.intro⟩, True.intro⟩, step353152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174257 : Forces 13 101 12 [1,4,0,2,10,0,7,11,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step262483
  decide +kernel

theorem step174258 : Forces 13 101 12 [1,4,0,2,10,0,7,0,11,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step107951 : Forces 13 101 11 [1,4,0,2,10,0,7,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step174254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174255⟩, True.intro⟩, True.intro⟩, step174256⟩, True.intro⟩, step174257⟩, step174258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107952 : Forces 13 101 11 [1,4,0,2,0,10,7,0,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107953 : Forces 13 101 11 [1,4,0,2,0,0,7,10,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step174259 : Forces 13 101 12 [1,4,0,2,0,0,7,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174260 : Forces 13 101 12 [1,4,11,2,0,0,7,0,10,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step262484 : Forces 13 101 13 [1,4,0,2,11,0,7,0,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step262485 : Forces 13 101 13 [1,4,12,2,11,0,7,0,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262486 : Forces 13 101 13 [1,4,0,2,11,12,7,0,10,8,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x54941c420c2c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step262487 : Forces 13 101 13 [1,4,0,2,11,0,7,12,10,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step174261 : Forces 13 101 12 [1,4,0,2,11,0,7,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step262484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262485⟩, True.intro⟩, True.intro⟩, step262486⟩, True.intro⟩, step262487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174262 : Forces 13 101 12 [1,4,0,2,0,11,7,0,10,8,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step174263 : Forces 13 101 12 [1,4,0,2,0,0,7,11,10,8,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107954 : Forces 13 101 11 [1,4,0,2,0,0,7,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step174259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174260⟩, True.intro⟩, step174261⟩, step174262⟩, True.intro⟩, step174263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56089 : Forces 13 101 10 [1,4,0,2,0,0,7,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step107949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107950⟩, True.intro⟩, step107951⟩, step107952⟩, True.intro⟩, step107953⟩, step107954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25325 : Forces 13 101 9 [1,4,0,2,0,0,7,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56089
  decide +kernel

theorem step11438 : Forces 13 101 8 [1,4,0,2,0,0,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step25319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25320⟩, True.intro⟩, step25321⟩, step25322⟩, True.intro⟩, step25323⟩, step25324⟩, step25325⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
