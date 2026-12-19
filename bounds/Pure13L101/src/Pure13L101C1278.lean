import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37817 : Forces 13 101 9 [1,4,0,0,0,0,3,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step37818 : Forces 13 101 9 [1,4,8,0,0,0,3,6,0,7,0,2] [] Required := by
  refine priced 10 [(2,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc5ac294a)] ?_
  decide +kernel

theorem step139955 : Forces 13 101 11 [1,4,0,8,0,0,3,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step139956 : Forces 13 101 11 [1,4,10,8,0,0,3,6,0,7,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4d11ca40a51852882942),(833,p 0x64c5a8a92940949c89a2948),(833,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step217348 : Forces 13 101 12 [1,4,0,8,10,0,3,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217349 : Forces 13 101 12 [1,4,11,8,10,0,3,6,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217350 : Forces 13 101 12 [1,4,0,8,10,11,3,6,0,7,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a326250312718930a494524844818840c2),(277,p 0x3262d454a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step217351 : Forces 13 101 12 [1,4,0,8,10,0,3,6,11,7,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217352 : Forces 13 101 12 [1,4,0,8,10,0,3,6,0,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step139957 : Forces 13 101 11 [1,4,0,8,10,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step217348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217349⟩, True.intro⟩, True.intro⟩, step217350⟩, True.intro⟩, True.intro⟩, step217351⟩, True.intro⟩, step217352⟩, True.intro⟩
  decide +kernel

theorem step217353 : Forces 13 101 12 [1,4,0,8,0,10,3,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217354 : Forces 13 101 12 [1,4,11,8,0,10,3,6,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step217355 : Forces 13 101 12 [1,4,0,8,11,10,3,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step217356 : Forces 13 101 12 [1,4,0,8,0,10,3,6,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step217357 : Forces 13 101 12 [1,4,0,8,0,10,3,6,0,7,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step139958 : Forces 13 101 11 [1,4,0,8,0,10,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step217353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217354⟩, True.intro⟩, step217355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217356⟩, True.intro⟩, step217357⟩, True.intro⟩
  decide +kernel

theorem step139959 : Forces 13 101 11 [1,4,0,8,0,0,3,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step217358 : Forces 13 101 12 [1,4,0,8,0,0,3,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217359 : Forces 13 101 12 [1,4,11,8,0,0,3,6,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217360 : Forces 13 101 12 [1,4,0,8,11,0,3,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381921 : Forces 13 101 14 [1,4,0,8,0,11,3,6,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381922 : Forces 13 101 14 [1,4,13,8,0,11,3,6,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step439626 : Forces 13 101 16 [1,4,0,8,13,11,3,6,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439627 : Forces 13 101 16 [1,4,15,8,13,11,3,6,0,7,10,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step439628 : Forces 13 101 16 [1,4,0,8,13,11,3,6,15,7,10,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step420935 : Forces 13 101 15 [1,4,0,8,13,11,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step439626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381923 : Forces 13 101 14 [1,4,0,8,13,11,3,6,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step420935
  decide +kernel

theorem step381924 : Forces 13 101 14 [1,4,0,8,0,11,3,6,13,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step310331 : Forces 13 101 13 [1,4,0,8,0,11,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step381921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381922⟩, True.intro⟩, step381923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217361 : Forces 13 101 12 [1,4,0,8,0,11,3,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step310331
  decide +kernel

theorem step217362 : Forces 13 101 12 [1,4,0,8,0,0,3,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step139960 : Forces 13 101 11 [1,4,0,8,0,0,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step217358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217359⟩, True.intro⟩, step217360⟩, step217361⟩, True.intro⟩, True.intro⟩, step217362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79475 : Forces 13 101 10 [1,4,0,8,0,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step139955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139956⟩, True.intro⟩, step139957⟩, step139958⟩, True.intro⟩, True.intro⟩, step139959⟩, True.intro⟩, step139960⟩, True.intro⟩
  decide +kernel

theorem step37819 : Forces 13 101 9 [1,4,0,8,0,0,3,6,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step79475
  decide +kernel

theorem step139961 : Forces 13 101 11 [1,4,0,0,8,0,3,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217363 : Forces 13 101 12 [1,4,10,0,8,0,3,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217364 : Forces 13 101 12 [1,4,10,11,8,0,3,6,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217365 : Forces 13 101 12 [1,4,10,0,8,11,3,6,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217366 : Forces 13 101 12 [1,4,10,0,8,0,3,6,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step310332 : Forces 13 101 13 [1,4,10,0,8,0,3,6,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step310333 : Forces 13 101 13 [1,4,10,12,8,0,3,6,0,7,11,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step310334 : Forces 13 101 13 [1,4,10,0,8,12,3,6,0,7,11,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step310335 : Forces 13 101 13 [1,4,10,0,8,0,3,6,12,7,11,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217367 : Forces 13 101 12 [1,4,10,0,8,0,3,6,0,7,11,2] [] Required := by
  refine splitGap ?_ step310332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310333⟩, True.intro⟩, step310334⟩, True.intro⟩, True.intro⟩, step310335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139962 : Forces 13 101 11 [1,4,10,0,8,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step217363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217364⟩, True.intro⟩, step217365⟩, True.intro⟩, True.intro⟩, step217366⟩, True.intro⟩, step217367⟩, True.intro⟩
  decide +kernel

theorem step217368 : Forces 13 101 12 [1,4,0,10,8,0,3,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217369 : Forces 13 101 12 [1,4,11,10,8,0,3,6,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217370 : Forces 13 101 12 [1,4,0,10,8,11,3,6,0,7,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a326250312718930a494524844818840c2),(277,p 0x3262d454a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step217371 : Forces 13 101 12 [1,4,0,10,8,0,3,6,11,7,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217372 : Forces 13 101 12 [1,4,0,10,8,0,3,6,0,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step139963 : Forces 13 101 11 [1,4,0,10,8,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step217368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217369⟩, True.intro⟩, True.intro⟩, step217370⟩, True.intro⟩, True.intro⟩, step217371⟩, True.intro⟩, step217372⟩, True.intro⟩
  decide +kernel

theorem step139964 : Forces 13 101 11 [1,4,0,0,8,10,3,6,0,7,0,2] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step139965 : Forces 13 101 11 [1,4,0,0,8,0,3,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step217373 : Forces 13 101 12 [1,4,0,0,8,0,3,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step381925 : Forces 13 101 14 [1,4,11,0,8,0,3,6,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step420936 : Forces 13 101 15 [1,4,11,13,8,0,3,6,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step420937 : Forces 13 101 15 [1,4,11,13,8,14,3,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step420938 : Forces 13 101 15 [1,4,11,13,8,0,3,6,14,7,10,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step381926 : Forces 13 101 14 [1,4,11,13,8,0,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step420936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420937⟩, True.intro⟩, True.intro⟩, step420938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381927 : Forces 13 101 14 [1,4,11,0,8,13,3,6,0,7,10,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step381928 : Forces 13 101 14 [1,4,11,0,8,0,3,6,13,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step310336 : Forces 13 101 13 [1,4,11,0,8,0,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step381925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381926⟩, True.intro⟩, step381927⟩, True.intro⟩, True.intro⟩, step381928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217374 : Forces 13 101 12 [1,4,11,0,8,0,3,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step310336
  decide +kernel

theorem step217375 : Forces 13 101 12 [1,4,0,11,8,0,3,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step217376 : Forces 13 101 12 [1,4,0,0,8,11,3,6,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step217377 : Forces 13 101 12 [1,4,0,0,8,0,3,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step139966 : Forces 13 101 11 [1,4,0,0,8,0,3,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step217373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217374⟩, step217375⟩, True.intro⟩, step217376⟩, True.intro⟩, True.intro⟩, step217377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79476 : Forces 13 101 10 [1,4,0,0,8,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step139961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139962⟩, step139963⟩, True.intro⟩, step139964⟩, True.intro⟩, True.intro⟩, step139965⟩, True.intro⟩, step139966⟩, True.intro⟩
  decide +kernel

theorem step37820 : Forces 13 101 9 [1,4,0,0,8,0,3,6,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step79476
  decide +kernel

theorem step139967 : Forces 13 101 11 [1,4,0,0,0,8,3,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step139968 : Forces 13 101 11 [1,4,10,0,0,8,3,6,0,7,0,2] [] Required := by
  refine priced 9996 [(172,p 0x3262d464c4a0624e31262a99041882084102),(345,p 0x3262d454a4a0524e25262268841842082102),(345,p 0x19316a2a525025271e58841842082102),(2586,p 0x62d62529162108)] ?_
  decide +kernel

theorem step139969 : Forces 13 101 11 [1,4,0,10,0,8,3,6,0,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622394824418820c2),(417,p 0x19316a2a5250252722314824418820c2),(417,p 0x19316a2a525025271e294824418820c2),(3333,p 0x5ad6)] ?_
  decide +kernel

theorem step139970 : Forces 13 101 11 [1,4,0,0,10,8,3,6,0,7,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step139971 : Forces 13 101 11 [1,4,0,0,0,8,3,6,10,7,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step139972 : Forces 13 101 11 [1,4,0,0,0,8,3,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step79477 : Forces 13 101 10 [1,4,0,0,0,8,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step139967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139968⟩, step139969⟩, step139970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139971⟩, True.intro⟩, step139972⟩, True.intro⟩
  decide +kernel

theorem step37821 : Forces 13 101 9 [1,4,0,0,0,8,3,6,0,7,0,2] [] Required := by
  refine advance 6 8 ?_ step79477
  decide +kernel

theorem step37822 : Forces 13 101 9 [1,4,0,0,0,0,3,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step217378 : Forces 13 101 12 [1,4,0,0,0,0,3,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step217379 : Forces 13 101 12 [1,4,11,0,0,0,3,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310337 : Forces 13 101 13 [1,4,0,11,0,0,3,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310338 : Forces 13 101 13 [1,4,12,11,0,0,3,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step381929 : Forces 13 101 14 [1,4,0,11,12,0,3,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381930 : Forces 13 101 14 [1,4,13,11,12,0,3,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420939 : Forces 13 101 15 [1,4,0,11,12,13,3,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420940 : Forces 13 101 15 [1,4,14,11,12,13,3,6,0,7,8,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step420941 : Forces 13 101 15 [1,4,0,11,12,13,3,6,14,7,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step381931 : Forces 13 101 14 [1,4,0,11,12,13,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step420939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381932 : Forces 13 101 14 [1,4,0,11,12,0,3,6,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step310339 : Forces 13 101 13 [1,4,0,11,12,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step381929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381930⟩, True.intro⟩, True.intro⟩, step381931⟩, True.intro⟩, True.intro⟩, step381932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310340 : Forces 13 101 13 [1,4,0,11,0,12,3,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310341 : Forces 13 101 13 [1,4,0,11,0,0,3,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step217380 : Forces 13 101 12 [1,4,0,11,0,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step310337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310338⟩, True.intro⟩, step310339⟩, step310340⟩, True.intro⟩, True.intro⟩, step310341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310342 : Forces 13 101 13 [1,4,0,0,11,0,3,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310343 : Forces 13 101 13 [1,4,12,0,11,0,3,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step381933 : Forces 13 101 14 [1,4,0,12,11,0,3,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381934 : Forces 13 101 14 [1,4,13,12,11,0,3,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420942 : Forces 13 101 15 [1,4,0,12,11,13,3,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420943 : Forces 13 101 15 [1,4,14,12,11,13,3,6,0,7,8,2] [] Required := by
  refine priced 2 [(2,p 0x4a52)] ?_
  decide +kernel

theorem step420944 : Forces 13 101 15 [1,4,0,12,11,13,3,6,14,7,8,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step381935 : Forces 13 101 14 [1,4,0,12,11,13,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step420942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381936 : Forces 13 101 14 [1,4,0,12,11,0,3,6,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step310344 : Forces 13 101 13 [1,4,0,12,11,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step381933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381934⟩, True.intro⟩, True.intro⟩, step381935⟩, True.intro⟩, True.intro⟩, step381936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310345 : Forces 13 101 13 [1,4,0,0,11,12,3,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310346 : Forces 13 101 13 [1,4,0,0,11,0,3,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step217381 : Forces 13 101 12 [1,4,0,0,11,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step310342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310343⟩, step310344⟩, True.intro⟩, step310345⟩, True.intro⟩, True.intro⟩, step310346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217382 : Forces 13 101 12 [1,4,0,0,0,11,3,6,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step217383 : Forces 13 101 12 [1,4,0,0,0,0,3,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139973 : Forces 13 101 11 [1,4,0,0,0,0,3,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step217378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217379⟩, step217380⟩, step217381⟩, step217382⟩, True.intro⟩, True.intro⟩, step217383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79478 : Forces 13 101 10 [1,4,0,0,0,0,3,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139973
  decide +kernel

theorem step37823 : Forces 13 101 9 [1,4,0,0,0,0,3,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step79478
  decide +kernel

theorem step16944 : Forces 13 101 8 [1,4,0,0,0,0,3,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step37817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37818⟩, step37819⟩, step37820⟩, step37821⟩, True.intro⟩, True.intro⟩, step37822⟩, True.intro⟩, step37823⟩, True.intro⟩
  decide +kernel

theorem step16945 : Forces 13 101 8 [1,4,0,0,0,0,3,6,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step16946 : Forces 13 101 8 [1,4,0,0,0,0,3,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step37824 : Forces 13 101 9 [1,4,7,0,0,0,3,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step37825 : Forces 13 101 9 [1,4,7,8,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step79479 : Forces 13 101 10 [1,4,7,0,8,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79480 : Forces 13 101 10 [1,4,7,9,8,0,3,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79481 : Forces 13 101 10 [1,4,7,0,8,9,3,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79482 : Forces 13 101 10 [1,4,7,0,8,0,3,9,6,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step139974 : Forces 13 101 11 [1,4,7,0,8,0,3,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139975 : Forces 13 101 11 [1,4,7,10,8,0,3,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step420945 : Forces 13 101 15 [1,4,7,0,8,10,3,0,6,9,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step420946 : Forces 13 101 15 [1,4,7,14,8,10,3,0,6,9,0,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step420947 : Forces 13 101 15 [1,4,7,0,8,10,3,14,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step450032 : Forces 13 101 18 [1,4,7,0,8,10,3,0,6,9,14,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step450033 : Forces 13 101 18 [1,4,7,17,8,10,3,0,6,9,14,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step450034 : Forces 13 101 18 [1,4,7,0,8,10,3,17,6,9,14,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step447324 : Forces 13 101 17 [1,4,7,0,8,10,3,0,6,9,14,2] [] Required := by
  refine splitGap ?_ step450032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439629 : Forces 13 101 16 [1,4,7,0,8,10,3,0,6,9,14,2] [] Required := by
  refine advance 10 12 ?_ step447324
  decide +kernel

theorem step420948 : Forces 13 101 15 [1,4,7,0,8,10,3,0,6,9,14,2] [] Required := by
  refine advance 8 10 ?_ step439629
  decide +kernel

theorem step381937 : Forces 13 101 14 [1,4,7,0,8,10,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step420945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420947⟩, True.intro⟩, True.intro⟩, step420948⟩, True.intro⟩
  decide +kernel

theorem step310347 : Forces 13 101 13 [1,4,7,0,8,10,3,0,6,9,0,2] [] Required := by
  refine advance 5 7 ?_ step381937
  decide +kernel

theorem step217384 : Forces 13 101 12 [1,4,7,0,8,10,3,0,6,9,0,2] [] Required := by
  refine advance 0 3 ?_ step310347
  decide +kernel

theorem step139976 : Forces 13 101 11 [1,4,7,0,8,10,3,0,6,9,0,2] [] Required := by
  refine advance 1 3 ?_ step217384
  decide +kernel

theorem step139977 : Forces 13 101 11 [1,4,7,0,8,0,3,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step139978 : Forces 13 101 11 [1,4,7,0,8,0,3,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79483 : Forces 13 101 10 [1,4,7,0,8,0,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step139974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139975⟩, True.intro⟩, step139976⟩, True.intro⟩, step139977⟩, True.intro⟩, True.intro⟩, step139978⟩, True.intro⟩
  decide +kernel

theorem step79484 : Forces 13 101 10 [1,4,7,0,8,0,3,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37826 : Forces 13 101 9 [1,4,7,0,8,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79480⟩, True.intro⟩, step79481⟩, True.intro⟩, step79482⟩, True.intro⟩, step79483⟩, step79484⟩, True.intro⟩
  decide +kernel

theorem step37827 : Forces 13 101 9 [1,4,7,0,0,8,3,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step37828 : Forces 13 101 9 [1,4,7,0,0,0,3,8,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step79485 : Forces 13 101 10 [1,4,7,0,0,0,3,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a278a41852082902),(1,p 0x64c5a862d24c941c89e68841842082102),(1,p 0x3262d44c841c79a2908)] ?_
  decide +kernel

theorem step79486 : Forces 13 101 10 [1,4,7,9,0,0,3,0,6,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a499283913c52902946),(1,p 0x64c5a899283913c52902946)] ?_
  decide +kernel

theorem step139979 : Forces 13 101 11 [1,4,7,0,9,0,3,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139980 : Forces 13 101 11 [1,4,7,10,9,0,3,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step139981 : Forces 13 101 11 [1,4,7,0,9,10,3,0,6,8,0,2] [] Required := by
  refine priced 10001 [(769,p 0x19316a18b495290712830841478a41852082902),(385,p 0xc98b50c5a4a94838941858a41842082102),(3077,p 0x5ad6)] ?_
  decide +kernel

theorem step139982 : Forces 13 101 11 [1,4,7,0,9,0,3,10,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step139983 : Forces 13 101 11 [1,4,7,0,9,0,3,0,6,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79487 : Forces 13 101 10 [1,4,7,0,9,0,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step139979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139980⟩, True.intro⟩, step139981⟩, True.intro⟩, step139982⟩, True.intro⟩, True.intro⟩, step139983⟩, True.intro⟩
  decide +kernel

theorem step79488 : Forces 13 101 10 [1,4,7,0,0,9,3,0,6,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79489 : Forces 13 101 10 [1,4,7,0,0,0,3,9,6,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step79490 : Forces 13 101 10 [1,4,7,0,0,0,3,0,6,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37829 : Forces 13 101 9 [1,4,7,0,0,0,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step79485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79486⟩, step79487⟩, step79488⟩, True.intro⟩, step79489⟩, True.intro⟩, True.intro⟩, step79490⟩, True.intro⟩
  decide +kernel

theorem step79491 : Forces 13 101 10 [1,4,7,0,0,0,3,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step79492 : Forces 13 101 10 [1,4,7,9,0,0,3,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step381938 : Forces 13 101 14 [1,4,7,0,9,0,3,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step420949 : Forces 13 101 15 [1,4,7,13,9,0,3,0,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step439630 : Forces 13 101 16 [1,4,7,13,9,14,3,0,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439631 : Forces 13 101 16 [1,4,7,13,9,14,3,15,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step439632 : Forces 13 101 16 [1,4,7,13,9,14,3,0,6,15,8,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step420950 : Forces 13 101 15 [1,4,7,13,9,14,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step439630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439631⟩, True.intro⟩, step439632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420951 : Forces 13 101 15 [1,4,7,13,9,0,3,14,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step420952 : Forces 13 101 15 [1,4,7,13,9,0,3,0,6,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step381939 : Forces 13 101 14 [1,4,7,13,9,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step420949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420950⟩, True.intro⟩, step420951⟩, True.intro⟩, step420952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420953 : Forces 13 101 15 [1,4,7,0,9,13,3,0,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420954 : Forces 13 101 15 [1,4,7,14,9,13,3,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step439633 : Forces 13 101 16 [1,4,7,0,9,13,3,14,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439634 : Forces 13 101 16 [1,4,7,15,9,13,3,14,6,0,8,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step439635 : Forces 13 101 16 [1,4,7,0,9,13,3,14,6,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step420955 : Forces 13 101 15 [1,4,7,0,9,13,3,14,6,0,8,2] [] Required := by
  refine splitGap ?_ step439633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420956 : Forces 13 101 15 [1,4,7,0,9,13,3,0,6,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step381940 : Forces 13 101 14 [1,4,7,0,9,13,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step420953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420955⟩, True.intro⟩, step420956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420957 : Forces 13 101 15 [1,4,7,0,9,0,3,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439636 : Forces 13 101 16 [1,4,7,14,9,0,3,13,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450035 : Forces 13 101 18 [1,4,7,14,9,15,3,13,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450036 : Forces 13 101 18 [1,4,7,14,9,15,3,13,6,17,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step447325 : Forces 13 101 17 [1,4,7,14,9,15,3,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step450035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439637 : Forces 13 101 16 [1,4,7,14,9,15,3,13,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step447325
  decide +kernel

theorem step439638 : Forces 13 101 16 [1,4,7,14,9,0,3,13,6,15,8,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step420958 : Forces 13 101 15 [1,4,7,14,9,0,3,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step439636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439639 : Forces 13 101 16 [1,4,7,0,9,14,3,13,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439640 : Forces 13 101 16 [1,4,7,15,9,14,3,13,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step439641 : Forces 13 101 16 [1,4,7,0,9,14,3,13,6,15,8,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step420959 : Forces 13 101 15 [1,4,7,0,9,14,3,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step439639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420960 : Forces 13 101 15 [1,4,7,0,9,0,3,13,6,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step381941 : Forces 13 101 14 [1,4,7,0,9,0,3,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step420957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420958⟩, True.intro⟩, step420959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420961 : Forces 13 101 15 [1,4,7,0,9,0,3,0,6,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420962 : Forces 13 101 15 [1,4,7,14,9,0,3,0,6,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step420963 : Forces 13 101 15 [1,4,7,0,9,14,3,0,6,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step420964 : Forces 13 101 15 [1,4,7,0,9,0,3,14,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step381942 : Forces 13 101 14 [1,4,7,0,9,0,3,0,6,13,8,2] [] Required := by
  refine splitGap ?_ step420961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420962⟩, True.intro⟩, step420963⟩, True.intro⟩, step420964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310348 : Forces 13 101 13 [1,4,7,0,9,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step381938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381939⟩, True.intro⟩, step381940⟩, True.intro⟩, step381941⟩, True.intro⟩, step381942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217385 : Forces 13 101 12 [1,4,7,0,9,0,3,0,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step310348
  decide +kernel

theorem step139984 : Forces 13 101 11 [1,4,7,0,9,0,3,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step217385
  decide +kernel

theorem step79493 : Forces 13 101 10 [1,4,7,0,9,0,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139984
  decide +kernel

theorem step79494 : Forces 13 101 10 [1,4,7,0,0,9,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79495 : Forces 13 101 10 [1,4,7,0,0,0,3,9,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step79496 : Forces 13 101 10 [1,4,7,0,0,0,3,0,6,9,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x54a41c79a58a41842082102),(3333,p 0x84207962108),(2223,p 0x294a)] ?_
  decide +kernel

theorem step37830 : Forces 13 101 9 [1,4,7,0,0,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step79491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79492⟩, step79493⟩, step79494⟩, True.intro⟩, step79495⟩, True.intro⟩, step79496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16947 : Forces 13 101 8 [1,4,7,0,0,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step37824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37825⟩, step37826⟩, step37827⟩, True.intro⟩, step37828⟩, True.intro⟩, step37829⟩, step37830⟩, True.intro⟩
  decide +kernel

end Pure13L101
