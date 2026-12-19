import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60735 : Forces 13 101 10 [1,5,0,0,0,0,8,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step60736 : Forces 13 101 10 [1,5,9,0,0,0,8,2,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x154c94a06962108),(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step181079 : Forces 13 101 12 [1,5,0,9,0,0,8,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268950 : Forces 13 101 13 [1,5,11,9,0,0,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step358353 : Forces 13 101 14 [1,5,11,9,12,0,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358354 : Forces 13 101 14 [1,5,11,9,12,13,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step408595 : Forces 13 101 15 [1,5,11,9,12,0,8,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step408596 : Forces 13 101 15 [1,5,11,9,12,14,8,2,13,0,4,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step408597 : Forces 13 101 15 [1,5,11,9,12,0,8,2,13,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358355 : Forces 13 101 14 [1,5,11,9,12,0,8,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358356 : Forces 13 101 14 [1,5,11,9,12,0,8,2,0,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step268951 : Forces 13 101 13 [1,5,11,9,12,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358354⟩, True.intro⟩, True.intro⟩, step358355⟩, step358356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268952 : Forces 13 101 13 [1,5,11,9,0,12,8,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step268953 : Forces 13 101 13 [1,5,11,9,0,0,8,2,12,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step268954 : Forces 13 101 13 [1,5,11,9,0,0,8,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step181080 : Forces 13 101 12 [1,5,11,9,0,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268951⟩, step268952⟩, True.intro⟩, True.intro⟩, step268953⟩, step268954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268955 : Forces 13 101 13 [1,5,0,9,11,0,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358357 : Forces 13 101 14 [1,5,12,9,11,0,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358358 : Forces 13 101 14 [1,5,12,9,11,13,8,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step408598 : Forces 13 101 15 [1,5,12,9,11,0,8,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step408599 : Forces 13 101 15 [1,5,12,9,11,14,8,2,13,0,4,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step408600 : Forces 13 101 15 [1,5,12,9,11,0,8,2,13,14,4,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step358359 : Forces 13 101 14 [1,5,12,9,11,0,8,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358360 : Forces 13 101 14 [1,5,12,9,11,0,8,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268956 : Forces 13 101 13 [1,5,12,9,11,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358358⟩, True.intro⟩, True.intro⟩, step358359⟩, step358360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268957 : Forces 13 101 13 [1,5,0,9,11,12,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358361 : Forces 13 101 14 [1,5,0,9,11,0,8,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step358362 : Forces 13 101 14 [1,5,13,9,11,0,8,2,12,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step358363 : Forces 13 101 14 [1,5,0,9,11,13,8,2,12,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e2c518828c2),(2500,p 0x18c6)] ?_
  decide +kernel

theorem step358364 : Forces 13 101 14 [1,5,0,9,11,0,8,2,12,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268958 : Forces 13 101 13 [1,5,0,9,11,0,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358362⟩, True.intro⟩, True.intro⟩, step358363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358365 : Forces 13 101 14 [1,5,0,9,11,0,8,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358366 : Forces 13 101 14 [1,5,13,9,11,0,8,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408601 : Forces 13 101 15 [1,5,0,9,11,13,8,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408602 : Forces 13 101 15 [1,5,14,9,11,13,8,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408603 : Forces 13 101 15 [1,5,0,9,11,13,8,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358367 : Forces 13 101 14 [1,5,0,9,11,13,8,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358368 : Forces 13 101 14 [1,5,0,9,11,0,8,2,13,12,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268959 : Forces 13 101 13 [1,5,0,9,11,0,8,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358366⟩, True.intro⟩, True.intro⟩, step358367⟩, True.intro⟩, True.intro⟩, step358368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181081 : Forces 13 101 12 [1,5,0,9,11,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268956⟩, True.intro⟩, True.intro⟩, step268957⟩, True.intro⟩, True.intro⟩, step268958⟩, step268959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268960 : Forces 13 101 13 [1,5,0,9,0,11,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268961 : Forces 13 101 13 [1,5,12,9,0,11,8,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step268962 : Forces 13 101 13 [1,5,0,9,12,11,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step358369 : Forces 13 101 14 [1,5,0,9,0,11,8,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358370 : Forces 13 101 14 [1,5,13,9,0,11,8,2,12,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step358371 : Forces 13 101 14 [1,5,0,9,13,11,8,2,12,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step358372 : Forces 13 101 14 [1,5,0,9,0,11,8,2,12,13,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268963 : Forces 13 101 13 [1,5,0,9,0,11,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358370⟩, True.intro⟩, step358371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268964 : Forces 13 101 13 [1,5,0,9,0,11,8,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181082 : Forces 13 101 12 [1,5,0,9,0,11,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268961⟩, True.intro⟩, step268962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268963⟩, step268964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181083 : Forces 13 101 12 [1,5,0,9,0,0,8,2,11,0,4,3] [] Required := by
  refine priced 10004 [(328,p 0x19314918a40c51c9a239482c518828c2),(164,p 0x19314918a40b51c9a239482c518828c2),(328,p 0x19314918a40b51c9a231482c418820c2),(164,p 0x64a52489a294824418820c2),(2295,p 0x34529418c6)] ?_
  decide +kernel

theorem step268965 : Forces 13 101 13 [1,5,0,9,0,0,8,2,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268966 : Forces 13 101 13 [1,5,12,9,0,0,8,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step358373 : Forces 13 101 14 [1,5,0,9,12,0,8,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358374 : Forces 13 101 14 [1,5,13,9,12,0,8,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358375 : Forces 13 101 14 [1,5,0,9,12,13,8,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358376 : Forces 13 101 14 [1,5,0,9,12,0,8,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268967 : Forces 13 101 13 [1,5,0,9,12,0,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358374⟩, True.intro⟩, True.intro⟩, step358375⟩, True.intro⟩, True.intro⟩, step358376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358377 : Forces 13 101 14 [1,5,0,9,0,12,8,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358378 : Forces 13 101 14 [1,5,13,9,0,12,8,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358379 : Forces 13 101 14 [1,5,0,9,13,12,8,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step358380 : Forces 13 101 14 [1,5,0,9,0,12,8,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268968 : Forces 13 101 13 [1,5,0,9,0,12,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358378⟩, True.intro⟩, step358379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268969 : Forces 13 101 13 [1,5,0,9,0,0,8,2,12,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step181084 : Forces 13 101 12 [1,5,0,9,0,0,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step268965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268966⟩, True.intro⟩, step268967⟩, step268968⟩, True.intro⟩, True.intro⟩, step268969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113363 : Forces 13 101 11 [1,5,0,9,0,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181080⟩, True.intro⟩, step181081⟩, step181082⟩, True.intro⟩, True.intro⟩, step181083⟩, step181084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60737 : Forces 13 101 10 [1,5,0,9,0,0,8,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step113363
  decide +kernel

theorem step181085 : Forces 13 101 12 [1,5,0,0,9,0,8,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268970 : Forces 13 101 13 [1,5,11,0,9,0,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step358381 : Forces 13 101 14 [1,5,11,12,9,0,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358382 : Forces 13 101 14 [1,5,11,12,9,13,8,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step358383 : Forces 13 101 14 [1,5,11,12,9,0,8,2,13,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358384 : Forces 13 101 14 [1,5,11,12,9,0,8,2,0,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step268971 : Forces 13 101 13 [1,5,11,12,9,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358382⟩, True.intro⟩, True.intro⟩, step358383⟩, step358384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358385 : Forces 13 101 14 [1,5,11,0,9,12,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step358386 : Forces 13 101 14 [1,5,11,13,9,12,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step408604 : Forces 13 101 15 [1,5,11,0,9,12,8,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408605 : Forces 13 101 15 [1,5,11,14,9,12,8,2,13,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408606 : Forces 13 101 15 [1,5,11,0,9,12,8,2,13,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358387 : Forces 13 101 14 [1,5,11,0,9,12,8,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358388 : Forces 13 101 14 [1,5,11,0,9,12,8,2,0,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step268972 : Forces 13 101 13 [1,5,11,0,9,12,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358387⟩, step358388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268973 : Forces 13 101 13 [1,5,11,0,9,0,8,2,12,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step268974 : Forces 13 101 13 [1,5,11,0,9,0,8,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step181086 : Forces 13 101 12 [1,5,11,0,9,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268971⟩, True.intro⟩, step268972⟩, True.intro⟩, True.intro⟩, step268973⟩, step268974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268975 : Forces 13 101 13 [1,5,0,11,9,0,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358389 : Forces 13 101 14 [1,5,12,11,9,0,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358390 : Forces 13 101 14 [1,5,12,11,9,13,8,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step358391 : Forces 13 101 14 [1,5,12,11,9,0,8,2,13,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358392 : Forces 13 101 14 [1,5,12,11,9,0,8,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268976 : Forces 13 101 13 [1,5,12,11,9,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358390⟩, True.intro⟩, True.intro⟩, step358391⟩, step358392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268977 : Forces 13 101 13 [1,5,0,11,9,12,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358393 : Forces 13 101 14 [1,5,0,11,9,0,8,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step434089 : Forces 13 101 16 [1,5,13,11,9,0,8,2,12,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step434090 : Forces 13 101 16 [1,5,13,11,9,15,8,2,12,0,4,3] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step434091 : Forces 13 101 16 [1,5,13,11,9,0,8,2,12,15,4,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step408607 : Forces 13 101 15 [1,5,13,11,9,0,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step434089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358394 : Forces 13 101 14 [1,5,13,11,9,0,8,2,12,0,4,3] [] Required := by
  refine advance 7 9 ?_ step408607
  decide +kernel

theorem step358395 : Forces 13 101 14 [1,5,0,11,9,13,8,2,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358396 : Forces 13 101 14 [1,5,0,11,9,0,8,2,12,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268978 : Forces 13 101 13 [1,5,0,11,9,0,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358394⟩, True.intro⟩, True.intro⟩, step358395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358397 : Forces 13 101 14 [1,5,0,11,9,0,8,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358398 : Forces 13 101 14 [1,5,13,11,9,0,8,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408608 : Forces 13 101 15 [1,5,0,11,9,13,8,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408609 : Forces 13 101 15 [1,5,14,11,9,13,8,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408610 : Forces 13 101 15 [1,5,0,11,9,13,8,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358399 : Forces 13 101 14 [1,5,0,11,9,13,8,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358400 : Forces 13 101 14 [1,5,0,11,9,0,8,2,13,12,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268979 : Forces 13 101 13 [1,5,0,11,9,0,8,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358398⟩, True.intro⟩, True.intro⟩, step358399⟩, True.intro⟩, True.intro⟩, step358400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181087 : Forces 13 101 12 [1,5,0,11,9,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268976⟩, True.intro⟩, True.intro⟩, step268977⟩, True.intro⟩, True.intro⟩, step268978⟩, step268979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268980 : Forces 13 101 13 [1,5,0,0,9,11,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step358401 : Forces 13 101 14 [1,5,12,0,9,11,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step358402 : Forces 13 101 14 [1,5,12,13,9,11,8,2,0,0,4,3] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step408611 : Forces 13 101 15 [1,5,12,0,9,11,8,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408612 : Forces 13 101 15 [1,5,12,14,9,11,8,2,13,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408613 : Forces 13 101 15 [1,5,12,0,9,11,8,2,13,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step358403 : Forces 13 101 14 [1,5,12,0,9,11,8,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358404 : Forces 13 101 14 [1,5,12,0,9,11,8,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268981 : Forces 13 101 13 [1,5,12,0,9,11,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358403⟩, step358404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268982 : Forces 13 101 13 [1,5,0,12,9,11,8,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step358405 : Forces 13 101 14 [1,5,0,0,9,11,8,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358406 : Forces 13 101 14 [1,5,13,0,9,11,8,2,12,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step358407 : Forces 13 101 14 [1,5,0,13,9,11,8,2,12,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step358408 : Forces 13 101 14 [1,5,0,0,9,11,8,2,12,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268983 : Forces 13 101 13 [1,5,0,0,9,11,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358406⟩, step358407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268984 : Forces 13 101 13 [1,5,0,0,9,11,8,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181088 : Forces 13 101 12 [1,5,0,0,9,11,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268981⟩, step268982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268983⟩, step268984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181089 : Forces 13 101 12 [1,5,0,0,9,0,8,2,11,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51ca9262912c518828c2),(1,p 0x19314918a40c51c990628d2c518828c2),(5,p 0x18c61218c6)] ?_
  decide +kernel

theorem step268985 : Forces 13 101 13 [1,5,0,0,9,0,8,2,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268986 : Forces 13 101 13 [1,5,12,0,9,0,8,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step358409 : Forces 13 101 14 [1,5,0,12,9,0,8,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358410 : Forces 13 101 14 [1,5,13,12,9,0,8,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358411 : Forces 13 101 14 [1,5,0,12,9,13,8,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358412 : Forces 13 101 14 [1,5,0,12,9,0,8,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268987 : Forces 13 101 13 [1,5,0,12,9,0,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358410⟩, True.intro⟩, True.intro⟩, step358411⟩, True.intro⟩, True.intro⟩, step358412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358413 : Forces 13 101 14 [1,5,0,0,9,12,8,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step358414 : Forces 13 101 14 [1,5,13,0,9,12,8,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358415 : Forces 13 101 14 [1,5,0,13,9,12,8,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step358416 : Forces 13 101 14 [1,5,0,0,9,12,8,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268988 : Forces 13 101 13 [1,5,0,0,9,12,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358414⟩, step358415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268989 : Forces 13 101 13 [1,5,0,0,9,0,8,2,12,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step181090 : Forces 13 101 12 [1,5,0,0,9,0,8,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step268985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268986⟩, step268987⟩, True.intro⟩, step268988⟩, True.intro⟩, True.intro⟩, step268989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113364 : Forces 13 101 11 [1,5,0,0,9,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181086⟩, step181087⟩, True.intro⟩, step181088⟩, True.intro⟩, True.intro⟩, step181089⟩, step181090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60738 : Forces 13 101 10 [1,5,0,0,9,0,8,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step113364
  decide +kernel

theorem step181091 : Forces 13 101 12 [1,5,0,0,0,9,8,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step181092 : Forces 13 101 12 [1,5,11,0,0,9,8,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step268990 : Forces 13 101 13 [1,5,0,11,0,9,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268991 : Forces 13 101 13 [1,5,12,11,0,9,8,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358417 : Forces 13 101 14 [1,5,0,11,12,9,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358418 : Forces 13 101 14 [1,5,13,11,12,9,8,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step358419 : Forces 13 101 14 [1,5,0,11,12,9,8,2,13,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358420 : Forces 13 101 14 [1,5,0,11,12,9,8,2,0,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step268992 : Forces 13 101 13 [1,5,0,11,12,9,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358419⟩, step358420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358421 : Forces 13 101 14 [1,5,0,11,0,9,8,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358422 : Forces 13 101 14 [1,5,13,11,0,9,8,2,12,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step358423 : Forces 13 101 14 [1,5,0,11,13,9,8,2,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358424 : Forces 13 101 14 [1,5,0,11,0,9,8,2,12,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step268993 : Forces 13 101 13 [1,5,0,11,0,9,8,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358422⟩, True.intro⟩, step358423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268994 : Forces 13 101 13 [1,5,0,11,0,9,8,2,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step181093 : Forces 13 101 12 [1,5,0,11,0,9,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268991⟩, True.intro⟩, step268992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268993⟩, step268994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268995 : Forces 13 101 13 [1,5,0,0,11,9,8,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step268996 : Forces 13 101 13 [1,5,12,0,11,9,8,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358425 : Forces 13 101 14 [1,5,0,12,11,9,8,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358426 : Forces 13 101 14 [1,5,13,12,11,9,8,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step358427 : Forces 13 101 14 [1,5,0,12,11,9,8,2,13,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358428 : Forces 13 101 14 [1,5,0,12,11,9,8,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268997 : Forces 13 101 13 [1,5,0,12,11,9,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358427⟩, step358428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268998 : Forces 13 101 13 [1,5,0,0,11,9,8,2,12,0,4,3] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step268999 : Forces 13 101 13 [1,5,0,0,11,9,8,2,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step181094 : Forces 13 101 12 [1,5,0,0,11,9,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268996⟩, step268997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268998⟩, step268999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181095 : Forces 13 101 12 [1,5,0,0,0,9,8,2,11,0,4,3] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step181096 : Forces 13 101 12 [1,5,0,0,0,9,8,2,0,11,4,3] [] Required := by
  refine priced 9999 [(476,p 0xc98940a49c4a4c44d24418820c2),(2381,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step113365 : Forces 13 101 11 [1,5,0,0,0,9,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181092⟩, step181093⟩, step181094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181095⟩, step181096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60739 : Forces 13 101 10 [1,5,0,0,0,9,8,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step113365
  decide +kernel

theorem step60740 : Forces 13 101 10 [1,5,0,0,0,0,8,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x326292314814a39344d2c418820c2),(1,p 0x1a59218c6),(1,p 0x18c61218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step60741 : Forces 13 101 10 [1,5,0,0,0,0,8,2,0,9,4,3] [] Required := by
  refine priced 25 [(1,p 0x19312818939344d2c518828c2),(1,p 0x19312816939344d2c418820c2),(9,p 0x1a59218c6)] ?_
  decide +kernel

theorem step28341 : Forces 13 101 9 [1,5,0,0,0,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60736⟩, step60737⟩, step60738⟩, step60739⟩, True.intro⟩, True.intro⟩, step60740⟩, step60741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60742 : Forces 13 101 10 [1,5,0,0,0,0,0,2,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step60743 : Forces 13 101 10 [1,5,9,0,0,0,0,2,8,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a9a268a41852082902),(1,p 0x226962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step60744 : Forces 13 101 10 [1,5,0,9,0,0,0,2,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a9a231482c518828c2),(1,p 0xf34529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step60745 : Forces 13 101 10 [1,5,0,0,9,0,0,2,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d2c518828c2),(1,p 0xf18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step60746 : Forces 13 101 10 [1,5,0,0,0,9,0,2,8,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482649cc44d2c418820c2),(556,p 0x839c59218c6),(1666,p 0x59218c6)] ?_
  decide +kernel

theorem step60747 : Forces 13 101 10 [1,5,0,0,0,0,9,2,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x326292314814a39344d2c418820c2),(1,p 0x1a59218c6),(1,p 0x18c61218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step60748 : Forces 13 101 10 [1,5,0,0,0,0,0,2,8,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step28342 : Forces 13 101 9 [1,5,0,0,0,0,0,2,8,0,4,3] [] Required := by
  refine splitGap ?_ step60742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60743⟩, step60744⟩, step60745⟩, step60746⟩, step60747⟩, True.intro⟩, True.intro⟩, step60748⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
