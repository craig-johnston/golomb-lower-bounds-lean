import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11434 : Forces 13 101 8 [1,4,0,2,0,0,0,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step11435 : Forces 13 101 8 [1,4,7,2,0,0,0,0,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11436 : Forces 13 101 8 [1,4,0,2,7,0,0,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step25312 : Forces 13 101 9 [1,4,0,2,0,7,0,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25313 : Forces 13 101 9 [1,4,8,2,0,7,0,0,0,0,6,3] [] Required := by
  refine priced 1 [(1,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step25314 : Forces 13 101 9 [1,4,0,2,8,7,0,0,0,0,6,3] [] Required := by
  refine priced 10002 [(667,p 0x32cb2a92730839441c834618830c2),(333,p 0x32caa890730739439c824418820c2),(333,p 0xba689e39cc),(334,p 0x2a4a52)] ?_
  decide +kernel

theorem step107907 : Forces 13 101 11 [1,4,0,2,0,7,8,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107908 : Forces 13 101 11 [1,4,10,2,0,7,8,0,0,0,6,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step107909 : Forces 13 101 11 [1,4,0,2,10,7,8,0,0,0,6,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step174139 : Forces 13 101 12 [1,4,0,2,0,7,8,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174140 : Forces 13 101 12 [1,4,11,2,0,7,8,10,0,0,6,3] [] Required := by
  refine collision 0 4 6 8 18 ?_
  decide +kernel

theorem step174141 : Forces 13 101 12 [1,4,0,2,11,7,8,10,0,0,6,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step262352 : Forces 13 101 13 [1,4,0,2,0,7,8,10,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262353 : Forces 13 101 13 [1,4,12,2,0,7,8,10,11,0,6,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262354 : Forces 13 101 13 [1,4,0,2,12,7,8,10,11,0,6,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step262355 : Forces 13 101 13 [1,4,0,2,0,7,8,10,11,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step174142 : Forces 13 101 12 [1,4,0,2,0,7,8,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step262352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262353⟩, True.intro⟩, step262354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262356 : Forces 13 101 13 [1,4,0,2,0,7,8,10,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262357 : Forces 13 101 13 [1,4,12,2,0,7,8,10,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step353105 : Forces 13 101 14 [1,4,0,2,12,7,8,10,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353106 : Forces 13 101 14 [1,4,13,2,12,7,8,10,0,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step444777 : Forces 13 101 17 [1,4,0,2,12,7,8,10,13,11,6,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444778 : Forces 13 101 17 [1,4,16,2,12,7,8,10,13,11,6,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433000 : Forces 13 101 16 [1,4,0,2,12,7,8,10,13,11,6,3] [] Required := by
  refine splitGap ?_ step444777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405931 : Forces 13 101 15 [1,4,0,2,12,7,8,10,13,11,6,3] [] Required := by
  refine advance 5 7 ?_ step433000
  decide +kernel

theorem step353107 : Forces 13 101 14 [1,4,0,2,12,7,8,10,13,11,6,3] [] Required := by
  refine advance 3 5 ?_ step405931
  decide +kernel

theorem step262358 : Forces 13 101 13 [1,4,0,2,12,7,8,10,0,11,6,3] [] Required := by
  refine splitGap ?_ step353105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353108 : Forces 13 101 14 [1,4,0,2,0,7,8,10,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353109 : Forces 13 101 14 [1,4,13,2,0,7,8,10,12,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step353110 : Forces 13 101 14 [1,4,0,2,13,7,8,10,12,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step262359 : Forces 13 101 13 [1,4,0,2,0,7,8,10,12,11,6,3] [] Required := by
  refine splitGap ?_ step353108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353109⟩, True.intro⟩, step353110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174143 : Forces 13 101 12 [1,4,0,2,0,7,8,10,0,11,6,3] [] Required := by
  refine splitGap ?_ step262356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262357⟩, True.intro⟩, step262358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107910 : Forces 13 101 11 [1,4,0,2,0,7,8,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step174139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174140⟩, True.intro⟩, step174141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174142⟩, step174143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174144 : Forces 13 101 12 [1,4,0,2,0,7,8,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174145 : Forces 13 101 12 [1,4,11,2,0,7,8,0,10,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step262360 : Forces 13 101 13 [1,4,0,2,11,7,8,0,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262361 : Forces 13 101 13 [1,4,12,2,11,7,8,0,10,0,6,3] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step262362 : Forces 13 101 13 [1,4,0,2,11,7,8,12,10,0,6,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step262363 : Forces 13 101 13 [1,4,0,2,11,7,8,0,10,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step174146 : Forces 13 101 12 [1,4,0,2,11,7,8,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step262360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262362⟩, True.intro⟩, step262363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262364 : Forces 13 101 13 [1,4,0,2,0,7,8,11,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262365 : Forces 13 101 13 [1,4,12,2,0,7,8,11,10,0,6,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step262366 : Forces 13 101 13 [1,4,0,2,12,7,8,11,10,0,6,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step262367 : Forces 13 101 13 [1,4,0,2,0,7,8,11,10,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step174147 : Forces 13 101 12 [1,4,0,2,0,7,8,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step262364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262365⟩, True.intro⟩, step262366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262368 : Forces 13 101 13 [1,4,0,2,0,7,8,0,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262369 : Forces 13 101 13 [1,4,12,2,0,7,8,0,10,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262370 : Forces 13 101 13 [1,4,0,2,12,7,8,0,10,11,6,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step262371 : Forces 13 101 13 [1,4,0,2,0,7,8,12,10,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step174148 : Forces 13 101 12 [1,4,0,2,0,7,8,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step262368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262369⟩, True.intro⟩, step262370⟩, True.intro⟩, True.intro⟩, step262371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107911 : Forces 13 101 11 [1,4,0,2,0,7,8,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step174144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174145⟩, True.intro⟩, step174146⟩, True.intro⟩, True.intro⟩, step174147⟩, True.intro⟩, step174148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174149 : Forces 13 101 12 [1,4,0,2,0,7,8,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174150 : Forces 13 101 12 [1,4,11,2,0,7,8,0,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262372 : Forces 13 101 13 [1,4,0,2,11,7,8,0,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step262373 : Forces 13 101 13 [1,4,12,2,11,7,8,0,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262374 : Forces 13 101 13 [1,4,0,2,11,7,8,12,0,10,6,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step262375 : Forces 13 101 13 [1,4,0,2,11,7,8,0,12,10,6,3] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step174151 : Forces 13 101 12 [1,4,0,2,11,7,8,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step262372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262374⟩, step262375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174152 : Forces 13 101 12 [1,4,0,2,0,7,8,11,0,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step262376 : Forces 13 101 13 [1,4,0,2,0,7,8,0,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262377 : Forces 13 101 13 [1,4,12,2,0,7,8,0,11,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262378 : Forces 13 101 13 [1,4,0,2,12,7,8,0,11,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step262379 : Forces 13 101 13 [1,4,0,2,0,7,8,12,11,10,6,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174153 : Forces 13 101 12 [1,4,0,2,0,7,8,0,11,10,6,3] [] Required := by
  refine splitGap ?_ step262376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262377⟩, True.intro⟩, step262378⟩, True.intro⟩, True.intro⟩, step262379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107912 : Forces 13 101 11 [1,4,0,2,0,7,8,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step174149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174150⟩, True.intro⟩, step174151⟩, True.intro⟩, True.intro⟩, step174152⟩, step174153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56082 : Forces 13 101 10 [1,4,0,2,0,7,8,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step107907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107908⟩, True.intro⟩, step107909⟩, True.intro⟩, True.intro⟩, step107910⟩, step107911⟩, step107912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25315 : Forces 13 101 9 [1,4,0,2,0,7,8,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56082
  decide +kernel

theorem step107913 : Forces 13 101 11 [1,4,0,2,0,7,0,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107914 : Forces 13 101 11 [1,4,10,2,0,7,0,8,0,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step107915 : Forces 13 101 11 [1,4,0,2,10,7,0,8,0,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step174154 : Forces 13 101 12 [1,4,0,2,0,7,10,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174155 : Forces 13 101 12 [1,4,11,2,0,7,10,8,0,0,6,3] [] Required := by
  refine collision 0 4 6 8 18 ?_
  decide +kernel

theorem step174156 : Forces 13 101 12 [1,4,0,2,11,7,10,8,0,0,6,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step262380 : Forces 13 101 13 [1,4,0,2,0,7,10,8,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262381 : Forces 13 101 13 [1,4,12,2,0,7,10,8,11,0,6,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262382 : Forces 13 101 13 [1,4,0,2,12,7,10,8,11,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step262383 : Forces 13 101 13 [1,4,0,2,0,7,10,8,11,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step174157 : Forces 13 101 12 [1,4,0,2,0,7,10,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step262380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262381⟩, True.intro⟩, step262382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174158 : Forces 13 101 12 [1,4,0,2,0,7,10,8,0,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107916 : Forces 13 101 11 [1,4,0,2,0,7,10,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step174154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174155⟩, True.intro⟩, step174156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174157⟩, step174158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174159 : Forces 13 101 12 [1,4,0,2,0,7,0,8,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174160 : Forces 13 101 12 [1,4,11,2,0,7,0,8,10,0,6,3] [] Required := by
  refine collision 0 4 7 9 18 ?_
  decide +kernel

theorem step174161 : Forces 13 101 12 [1,4,0,2,11,7,0,8,10,0,6,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step174162 : Forces 13 101 12 [1,4,0,2,0,7,11,8,10,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step262384 : Forces 13 101 13 [1,4,0,2,0,7,0,8,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262385 : Forces 13 101 13 [1,4,12,2,0,7,0,8,10,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262386 : Forces 13 101 13 [1,4,0,2,12,7,0,8,10,11,6,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step262387 : Forces 13 101 13 [1,4,0,2,0,7,12,8,10,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step174163 : Forces 13 101 12 [1,4,0,2,0,7,0,8,10,11,6,3] [] Required := by
  refine splitGap ?_ step262384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262385⟩, True.intro⟩, step262386⟩, True.intro⟩, step262387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107917 : Forces 13 101 11 [1,4,0,2,0,7,0,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step174159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174160⟩, True.intro⟩, step174161⟩, True.intro⟩, step174162⟩, True.intro⟩, True.intro⟩, step174163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174164 : Forces 13 101 12 [1,4,0,2,0,7,0,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174165 : Forces 13 101 12 [1,4,11,2,0,7,0,8,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262388 : Forces 13 101 13 [1,4,0,2,11,7,0,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step262389 : Forces 13 101 13 [1,4,12,2,11,7,0,8,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step262390 : Forces 13 101 13 [1,4,0,2,11,7,12,8,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step262391 : Forces 13 101 13 [1,4,0,2,11,7,0,8,12,10,6,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step174166 : Forces 13 101 12 [1,4,0,2,11,7,0,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step262388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262390⟩, True.intro⟩, step262391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174167 : Forces 13 101 12 [1,4,0,2,0,7,11,8,0,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174168 : Forces 13 101 12 [1,4,0,2,0,7,0,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107918 : Forces 13 101 11 [1,4,0,2,0,7,0,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step174164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174165⟩, True.intro⟩, step174166⟩, True.intro⟩, step174167⟩, True.intro⟩, step174168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56083 : Forces 13 101 10 [1,4,0,2,0,7,0,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step107913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107914⟩, True.intro⟩, step107915⟩, True.intro⟩, step107916⟩, True.intro⟩, step107917⟩, step107918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25316 : Forces 13 101 9 [1,4,0,2,0,7,0,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56083
  decide +kernel

theorem step107919 : Forces 13 101 11 [1,4,0,2,0,7,0,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107920 : Forces 13 101 11 [1,4,10,2,0,7,0,0,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step174169 : Forces 13 101 12 [1,4,0,2,10,7,0,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step174170 : Forces 13 101 12 [1,4,11,2,10,7,0,0,8,0,6,3] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step174171 : Forces 13 101 12 [1,4,0,2,10,7,11,0,8,0,6,3] [] Required := by
  refine priced 10003 [(385,p 0xc98a4992907128308414420834618830c2),(769,p 0x32629254941c420c2c418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step174172 : Forces 13 101 12 [1,4,0,2,10,7,0,11,8,0,6,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step174173 : Forces 13 101 12 [1,4,0,2,10,7,0,0,8,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step107921 : Forces 13 101 11 [1,4,0,2,10,7,0,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step174169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174171⟩, step174172⟩, True.intro⟩, step174173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174174 : Forces 13 101 12 [1,4,0,2,0,7,10,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174175 : Forces 13 101 12 [1,4,11,2,0,7,10,0,8,0,6,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step262392 : Forces 13 101 13 [1,4,0,2,11,7,10,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262393 : Forces 13 101 13 [1,4,12,2,11,7,10,0,8,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step262394 : Forces 13 101 13 [1,4,0,2,11,7,10,12,8,0,6,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step262395 : Forces 13 101 13 [1,4,0,2,11,7,10,0,8,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step174176 : Forces 13 101 12 [1,4,0,2,11,7,10,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step262392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262394⟩, True.intro⟩, step262395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262396 : Forces 13 101 13 [1,4,0,2,0,7,10,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262397 : Forces 13 101 13 [1,4,12,2,0,7,10,11,8,0,6,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262398 : Forces 13 101 13 [1,4,0,2,12,7,10,11,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step262399 : Forces 13 101 13 [1,4,0,2,0,7,10,11,8,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step174177 : Forces 13 101 12 [1,4,0,2,0,7,10,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step262396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262397⟩, True.intro⟩, step262398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174178 : Forces 13 101 12 [1,4,0,2,0,7,10,0,8,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107922 : Forces 13 101 11 [1,4,0,2,0,7,10,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step174174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174175⟩, True.intro⟩, step174176⟩, True.intro⟩, True.intro⟩, step174177⟩, True.intro⟩, step174178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174179 : Forces 13 101 12 [1,4,0,2,0,7,0,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174180 : Forces 13 101 12 [1,4,11,2,0,7,0,10,8,0,6,3] [] Required := by
  refine collision 0 4 7 9 18 ?_
  decide +kernel

theorem step174181 : Forces 13 101 12 [1,4,0,2,11,7,0,10,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step174182 : Forces 13 101 12 [1,4,0,2,0,7,11,10,8,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step262400 : Forces 13 101 13 [1,4,0,2,0,7,0,10,8,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262401 : Forces 13 101 13 [1,4,12,2,0,7,0,10,8,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step262402 : Forces 13 101 13 [1,4,0,2,12,7,0,10,8,11,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step262403 : Forces 13 101 13 [1,4,0,2,0,7,12,10,8,11,6,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174183 : Forces 13 101 12 [1,4,0,2,0,7,0,10,8,11,6,3] [] Required := by
  refine splitGap ?_ step262400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262401⟩, True.intro⟩, step262402⟩, True.intro⟩, step262403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107923 : Forces 13 101 11 [1,4,0,2,0,7,0,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step174179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174180⟩, True.intro⟩, step174181⟩, True.intro⟩, step174182⟩, True.intro⟩, True.intro⟩, step174183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174184 : Forces 13 101 12 [1,4,0,2,0,7,0,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174185 : Forces 13 101 12 [1,4,11,2,0,7,0,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174186 : Forces 13 101 12 [1,4,0,2,11,7,0,0,8,10,6,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step174187 : Forces 13 101 12 [1,4,0,2,0,7,11,0,8,10,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step174188 : Forces 13 101 12 [1,4,0,2,0,7,0,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107924 : Forces 13 101 11 [1,4,0,2,0,7,0,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step174184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174185⟩, True.intro⟩, step174186⟩, True.intro⟩, step174187⟩, step174188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56084 : Forces 13 101 10 [1,4,0,2,0,7,0,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step107919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107920⟩, True.intro⟩, step107921⟩, True.intro⟩, step107922⟩, step107923⟩, True.intro⟩, step107924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25317 : Forces 13 101 9 [1,4,0,2,0,7,0,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56084
  decide +kernel

theorem step107925 : Forces 13 101 11 [1,4,0,2,0,7,0,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107926 : Forces 13 101 11 [1,4,10,2,0,7,0,0,0,8,6,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step107927 : Forces 13 101 11 [1,4,0,2,10,7,0,0,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step107928 : Forces 13 101 11 [1,4,0,2,0,7,10,0,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step174189 : Forces 13 101 12 [1,4,0,2,0,7,0,10,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174190 : Forces 13 101 12 [1,4,11,2,0,7,0,10,0,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step262404 : Forces 13 101 13 [1,4,0,2,11,7,0,10,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step262405 : Forces 13 101 13 [1,4,12,2,11,7,0,10,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step433001 : Forces 13 101 16 [1,4,0,2,11,7,12,10,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433002 : Forces 13 101 16 [1,4,15,2,11,7,12,10,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step433003 : Forces 13 101 16 [1,4,0,2,11,7,12,10,15,8,6,3] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step405932 : Forces 13 101 15 [1,4,0,2,11,7,12,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step433001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353111 : Forces 13 101 14 [1,4,0,2,11,7,12,10,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405932
  decide +kernel

theorem step262406 : Forces 13 101 13 [1,4,0,2,11,7,12,10,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step353111
  decide +kernel

theorem step262407 : Forces 13 101 13 [1,4,0,2,11,7,0,10,12,8,6,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step174191 : Forces 13 101 12 [1,4,0,2,11,7,0,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step262404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262406⟩, True.intro⟩, step262407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262408 : Forces 13 101 13 [1,4,0,2,0,7,11,10,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262409 : Forces 13 101 13 [1,4,12,2,0,7,11,10,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262410 : Forces 13 101 13 [1,4,0,2,12,7,11,10,0,8,6,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353112 : Forces 13 101 14 [1,4,0,2,0,7,11,10,12,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353113 : Forces 13 101 14 [1,4,13,2,0,7,11,10,12,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step353114 : Forces 13 101 14 [1,4,0,2,13,7,11,10,12,8,6,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step262411 : Forces 13 101 13 [1,4,0,2,0,7,11,10,12,8,6,3] [] Required := by
  refine splitGap ?_ step353112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353113⟩, True.intro⟩, step353114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174192 : Forces 13 101 12 [1,4,0,2,0,7,11,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step262408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262409⟩, True.intro⟩, step262410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262412 : Forces 13 101 13 [1,4,0,2,0,7,0,10,11,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262413 : Forces 13 101 13 [1,4,12,2,0,7,0,10,11,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262414 : Forces 13 101 13 [1,4,0,2,12,7,0,10,11,8,6,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262415 : Forces 13 101 13 [1,4,0,2,0,7,12,10,11,8,6,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174193 : Forces 13 101 12 [1,4,0,2,0,7,0,10,11,8,6,3] [] Required := by
  refine splitGap ?_ step262412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262413⟩, True.intro⟩, step262414⟩, True.intro⟩, step262415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107929 : Forces 13 101 11 [1,4,0,2,0,7,0,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step174189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174190⟩, True.intro⟩, step174191⟩, True.intro⟩, step174192⟩, True.intro⟩, step174193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174194 : Forces 13 101 12 [1,4,0,2,0,7,0,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174195 : Forces 13 101 12 [1,4,11,2,0,7,0,0,10,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step174196 : Forces 13 101 12 [1,4,0,2,11,7,0,0,10,8,6,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step174197 : Forces 13 101 12 [1,4,0,2,0,7,11,0,10,8,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step262416 : Forces 13 101 13 [1,4,0,2,0,7,0,11,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262417 : Forces 13 101 13 [1,4,12,2,0,7,0,11,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262418 : Forces 13 101 13 [1,4,0,2,12,7,0,11,10,8,6,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353115 : Forces 13 101 14 [1,4,0,2,0,7,12,11,10,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353116 : Forces 13 101 14 [1,4,13,2,0,7,12,11,10,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444779 : Forces 13 101 17 [1,4,0,2,13,7,12,11,10,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444780 : Forces 13 101 17 [1,4,16,2,13,7,12,11,10,8,6,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step433004 : Forces 13 101 16 [1,4,0,2,13,7,12,11,10,8,6,3] [] Required := by
  refine splitGap ?_ step444779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405933 : Forces 13 101 15 [1,4,0,2,13,7,12,11,10,8,6,3] [] Required := by
  refine advance 3 5 ?_ step433004
  decide +kernel

theorem step353117 : Forces 13 101 14 [1,4,0,2,13,7,12,11,10,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405933
  decide +kernel

theorem step262419 : Forces 13 101 13 [1,4,0,2,0,7,12,11,10,8,6,3] [] Required := by
  refine splitGap ?_ step353115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353116⟩, True.intro⟩, step353117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174198 : Forces 13 101 12 [1,4,0,2,0,7,0,11,10,8,6,3] [] Required := by
  refine splitGap ?_ step262416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262417⟩, True.intro⟩, step262418⟩, True.intro⟩, step262419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107930 : Forces 13 101 11 [1,4,0,2,0,7,0,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step174194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174195⟩, True.intro⟩, step174196⟩, True.intro⟩, step174197⟩, step174198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56085 : Forces 13 101 10 [1,4,0,2,0,7,0,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step107925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107926⟩, True.intro⟩, step107927⟩, True.intro⟩, step107928⟩, step107929⟩, step107930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25318 : Forces 13 101 9 [1,4,0,2,0,7,0,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56085
  decide +kernel

theorem step11437 : Forces 13 101 8 [1,4,0,2,0,7,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step25312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25313⟩, True.intro⟩, step25314⟩, True.intro⟩, step25315⟩, step25316⟩, step25317⟩, step25318⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
