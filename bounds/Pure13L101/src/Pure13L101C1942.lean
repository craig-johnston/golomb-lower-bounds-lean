import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46577 : Forces 13 101 9 [3,1,0,0,0,0,5,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46578 : Forces 13 101 9 [3,1,8,0,0,0,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160021 : Forces 13 101 11 [3,1,0,8,0,0,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160022 : Forces 13 101 11 [3,1,10,8,0,0,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step340345 : Forces 13 101 13 [3,1,0,8,10,0,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340346 : Forces 13 101 13 [3,1,12,8,10,0,5,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50252722318a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step399266 : Forces 13 101 14 [3,1,0,8,10,12,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399267 : Forces 13 101 14 [3,1,13,8,10,12,5,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step430319 : Forces 13 101 15 [3,1,0,8,10,12,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430320 : Forces 13 101 15 [3,1,14,8,10,12,5,6,13,0,7,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step430321 : Forces 13 101 15 [3,1,0,8,10,12,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step399268 : Forces 13 101 14 [3,1,0,8,10,12,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step430319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399269 : Forces 13 101 14 [3,1,0,8,10,12,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step340347 : Forces 13 101 13 [3,1,0,8,10,12,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step399266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399268⟩, step399269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340348 : Forces 13 101 13 [3,1,0,8,10,0,5,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step399270 : Forces 13 101 14 [3,1,0,8,10,0,5,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399271 : Forces 13 101 14 [3,1,13,8,10,0,5,6,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step399272 : Forces 13 101 14 [3,1,0,8,10,13,5,6,0,12,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step399273 : Forces 13 101 14 [3,1,0,8,10,0,5,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340349 : Forces 13 101 13 [3,1,0,8,10,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step399270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399271⟩, True.intro⟩, True.intro⟩, step399272⟩, True.intro⟩, True.intro⟩, step399273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244344 : Forces 13 101 12 [3,1,0,8,10,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step340345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340346⟩, True.intro⟩, True.intro⟩, step340347⟩, True.intro⟩, True.intro⟩, step340348⟩, step340349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160023 : Forces 13 101 11 [3,1,0,8,10,0,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244344
  decide +kernel

theorem step340350 : Forces 13 101 13 [3,1,0,8,0,10,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340351 : Forces 13 101 13 [3,1,12,8,0,10,5,6,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step399274 : Forces 13 101 14 [3,1,0,8,12,10,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399275 : Forces 13 101 14 [3,1,13,8,12,10,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step430322 : Forces 13 101 15 [3,1,0,8,12,10,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430323 : Forces 13 101 15 [3,1,14,8,12,10,5,6,13,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step430324 : Forces 13 101 15 [3,1,0,8,12,10,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step399276 : Forces 13 101 14 [3,1,0,8,12,10,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step430322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399277 : Forces 13 101 14 [3,1,0,8,12,10,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step340352 : Forces 13 101 13 [3,1,0,8,12,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step399274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399276⟩, step399277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399278 : Forces 13 101 14 [3,1,0,8,0,10,5,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399279 : Forces 13 101 14 [3,1,13,8,0,10,5,6,12,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step399280 : Forces 13 101 14 [3,1,0,8,13,10,5,6,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step430325 : Forces 13 101 15 [3,1,0,8,0,10,5,6,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430326 : Forces 13 101 15 [3,1,14,8,0,10,5,6,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step430327 : Forces 13 101 15 [3,1,0,8,14,10,5,6,12,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step399281 : Forces 13 101 14 [3,1,0,8,0,10,5,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step430325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430326⟩, True.intro⟩, step430327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340353 : Forces 13 101 13 [3,1,0,8,0,10,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step399278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399279⟩, True.intro⟩, step399280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340354 : Forces 13 101 13 [3,1,0,8,0,10,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step244345 : Forces 13 101 12 [3,1,0,8,0,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step340350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340351⟩, True.intro⟩, step340352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340353⟩, step340354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160024 : Forces 13 101 11 [3,1,0,8,0,10,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244345
  decide +kernel

theorem step340355 : Forces 13 101 13 [3,1,0,8,0,0,5,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step340356 : Forces 13 101 13 [3,1,12,8,0,0,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step399282 : Forces 13 101 14 [3,1,0,8,12,0,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399283 : Forces 13 101 14 [3,1,13,8,12,0,5,6,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step430328 : Forces 13 101 15 [3,1,0,8,12,13,5,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430329 : Forces 13 101 15 [3,1,14,8,12,13,5,6,10,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step430330 : Forces 13 101 15 [3,1,0,8,12,13,5,6,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step399284 : Forces 13 101 14 [3,1,0,8,12,13,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step430328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399285 : Forces 13 101 14 [3,1,0,8,12,0,5,6,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340357 : Forces 13 101 13 [3,1,0,8,12,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step399282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399283⟩, True.intro⟩, True.intro⟩, step399284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399286 : Forces 13 101 14 [3,1,0,8,0,12,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399287 : Forces 13 101 14 [3,1,13,8,0,12,5,6,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step399288 : Forces 13 101 14 [3,1,0,8,13,12,5,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step399289 : Forces 13 101 14 [3,1,0,8,0,12,5,6,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step340358 : Forces 13 101 13 [3,1,0,8,0,12,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step399286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399287⟩, True.intro⟩, step399288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340359 : Forces 13 101 13 [3,1,0,8,0,0,5,6,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244346 : Forces 13 101 12 [3,1,0,8,0,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step340355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340356⟩, True.intro⟩, step340357⟩, step340358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160025 : Forces 13 101 11 [3,1,0,8,0,0,5,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244346
  decide +kernel

theorem step340360 : Forces 13 101 13 [3,1,0,8,0,0,5,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step340361 : Forces 13 101 13 [3,1,12,8,0,0,5,6,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399290 : Forces 13 101 14 [3,1,0,8,12,0,5,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399291 : Forces 13 101 14 [3,1,13,8,12,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430331 : Forces 13 101 15 [3,1,0,8,12,13,5,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430332 : Forces 13 101 15 [3,1,14,8,12,13,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430333 : Forces 13 101 15 [3,1,0,8,12,13,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step399292 : Forces 13 101 14 [3,1,0,8,12,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step430331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399293 : Forces 13 101 14 [3,1,0,8,12,0,5,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step340362 : Forces 13 101 13 [3,1,0,8,12,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step399290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399291⟩, True.intro⟩, True.intro⟩, step399292⟩, True.intro⟩, True.intro⟩, step399293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340363 : Forces 13 101 13 [3,1,0,8,0,12,5,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340364 : Forces 13 101 13 [3,1,0,8,0,0,5,6,12,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step244347 : Forces 13 101 12 [3,1,0,8,0,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step340360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340361⟩, True.intro⟩, step340362⟩, step340363⟩, True.intro⟩, True.intro⟩, step340364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160026 : Forces 13 101 11 [3,1,0,8,0,0,5,6,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step244347
  decide +kernel

theorem step95554 : Forces 13 101 10 [3,1,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step160021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160022⟩, True.intro⟩, step160023⟩, step160024⟩, True.intro⟩, True.intro⟩, step160025⟩, step160026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46579 : Forces 13 101 9 [3,1,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95554
  decide +kernel

theorem step160027 : Forces 13 101 11 [3,1,0,0,8,0,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160028 : Forces 13 101 11 [3,1,10,0,8,0,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step340365 : Forces 13 101 13 [3,1,0,10,8,0,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step430334 : Forces 13 101 15 [3,1,12,10,8,0,5,6,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step430335 : Forces 13 101 15 [3,1,12,10,8,14,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step443662 : Forces 13 101 16 [3,1,12,10,8,0,5,6,14,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443663 : Forces 13 101 16 [3,1,12,10,8,15,5,6,14,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step443664 : Forces 13 101 16 [3,1,12,10,8,0,5,6,14,15,7,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step430336 : Forces 13 101 15 [3,1,12,10,8,0,5,6,14,0,7,2] [] Required := by
  refine splitGap ?_ step443662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430337 : Forces 13 101 15 [3,1,12,10,8,0,5,6,0,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step399294 : Forces 13 101 14 [3,1,12,10,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step430334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430335⟩, True.intro⟩, True.intro⟩, step430336⟩, step430337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340366 : Forces 13 101 13 [3,1,12,10,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step399294
  decide +kernel

theorem step399295 : Forces 13 101 14 [3,1,0,10,8,12,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399296 : Forces 13 101 14 [3,1,13,10,8,12,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step430338 : Forces 13 101 15 [3,1,0,10,8,12,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430339 : Forces 13 101 15 [3,1,14,10,8,12,5,6,13,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step430340 : Forces 13 101 15 [3,1,0,10,8,12,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step399297 : Forces 13 101 14 [3,1,0,10,8,12,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step430338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399298 : Forces 13 101 14 [3,1,0,10,8,12,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step340367 : Forces 13 101 13 [3,1,0,10,8,12,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step399295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399297⟩, step399298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340368 : Forces 13 101 13 [3,1,0,10,8,0,5,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step399299 : Forces 13 101 14 [3,1,0,10,8,0,5,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step443665 : Forces 13 101 16 [3,1,13,10,8,0,5,6,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443666 : Forces 13 101 16 [3,1,13,10,8,15,5,6,0,12,7,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step443667 : Forces 13 101 16 [3,1,13,10,8,0,5,6,15,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step430341 : Forces 13 101 15 [3,1,13,10,8,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step443665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443666⟩, True.intro⟩, True.intro⟩, step443667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399300 : Forces 13 101 14 [3,1,13,10,8,0,5,6,0,12,7,2] [] Required := by
  refine advance 1 3 ?_ step430341
  decide +kernel

theorem step399301 : Forces 13 101 14 [3,1,0,10,8,13,5,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step399302 : Forces 13 101 14 [3,1,0,10,8,0,5,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340369 : Forces 13 101 13 [3,1,0,10,8,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step399299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399300⟩, True.intro⟩, True.intro⟩, step399301⟩, True.intro⟩, True.intro⟩, step399302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244348 : Forces 13 101 12 [3,1,0,10,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step340365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340366⟩, True.intro⟩, True.intro⟩, step340367⟩, True.intro⟩, True.intro⟩, step340368⟩, step340369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160029 : Forces 13 101 11 [3,1,0,10,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244348
  decide +kernel

theorem step340370 : Forces 13 101 13 [3,1,0,0,8,10,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step340371 : Forces 13 101 13 [3,1,12,0,8,10,5,6,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step399303 : Forces 13 101 14 [3,1,0,12,8,10,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399304 : Forces 13 101 14 [3,1,13,12,8,10,5,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step399305 : Forces 13 101 14 [3,1,0,12,8,10,5,6,13,0,7,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step399306 : Forces 13 101 14 [3,1,0,12,8,10,5,6,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340372 : Forces 13 101 13 [3,1,0,12,8,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step399303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399305⟩, step399306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340373 : Forces 13 101 13 [3,1,0,0,8,10,5,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step340374 : Forces 13 101 13 [3,1,0,0,8,10,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step244349 : Forces 13 101 12 [3,1,0,0,8,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step340370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340371⟩, step340372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340373⟩, step340374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160030 : Forces 13 101 11 [3,1,0,0,8,10,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244349
  decide +kernel

theorem step340375 : Forces 13 101 13 [3,1,0,0,8,0,5,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step340376 : Forces 13 101 13 [3,1,12,0,8,0,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step399307 : Forces 13 101 14 [3,1,0,12,8,0,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step443668 : Forces 13 101 16 [3,1,13,12,8,0,5,6,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443669 : Forces 13 101 16 [3,1,13,12,8,15,5,6,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step443670 : Forces 13 101 16 [3,1,13,12,8,0,5,6,10,15,7,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step430342 : Forces 13 101 15 [3,1,13,12,8,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step443668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399308 : Forces 13 101 14 [3,1,13,12,8,0,5,6,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step430342
  decide +kernel

theorem step399309 : Forces 13 101 14 [3,1,0,12,8,13,5,6,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step399310 : Forces 13 101 14 [3,1,0,12,8,0,5,6,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340377 : Forces 13 101 13 [3,1,0,12,8,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step399307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399308⟩, True.intro⟩, True.intro⟩, step399309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399311 : Forces 13 101 14 [3,1,0,0,8,12,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399312 : Forces 13 101 14 [3,1,13,0,8,12,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step399313 : Forces 13 101 14 [3,1,0,13,8,12,5,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step399314 : Forces 13 101 14 [3,1,0,0,8,12,5,6,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step340378 : Forces 13 101 13 [3,1,0,0,8,12,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step399311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399312⟩, step399313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340379 : Forces 13 101 13 [3,1,0,0,8,0,5,6,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244350 : Forces 13 101 12 [3,1,0,0,8,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step340375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340376⟩, step340377⟩, True.intro⟩, step340378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160031 : Forces 13 101 11 [3,1,0,0,8,0,5,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244350
  decide +kernel

theorem step340380 : Forces 13 101 13 [3,1,0,0,8,0,5,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step340381 : Forces 13 101 13 [3,1,12,0,8,0,5,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step399315 : Forces 13 101 14 [3,1,0,12,8,0,5,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399316 : Forces 13 101 14 [3,1,13,12,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430343 : Forces 13 101 15 [3,1,0,12,8,13,5,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430344 : Forces 13 101 15 [3,1,14,12,8,13,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430345 : Forces 13 101 15 [3,1,0,12,8,13,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step399317 : Forces 13 101 14 [3,1,0,12,8,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step430343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399318 : Forces 13 101 14 [3,1,0,12,8,0,5,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step340382 : Forces 13 101 13 [3,1,0,12,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step399315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399316⟩, True.intro⟩, True.intro⟩, step399317⟩, True.intro⟩, True.intro⟩, step399318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340383 : Forces 13 101 13 [3,1,0,0,8,12,5,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340384 : Forces 13 101 13 [3,1,0,0,8,0,5,6,12,10,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step244351 : Forces 13 101 12 [3,1,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step340380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340381⟩, step340382⟩, True.intro⟩, step340383⟩, True.intro⟩, True.intro⟩, step340384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160032 : Forces 13 101 11 [3,1,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step244351
  decide +kernel

theorem step95555 : Forces 13 101 10 [3,1,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step160027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160028⟩, step160029⟩, True.intro⟩, step160030⟩, True.intro⟩, True.intro⟩, step160031⟩, step160032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46580 : Forces 13 101 9 [3,1,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95555
  decide +kernel

theorem step160033 : Forces 13 101 11 [3,1,0,0,0,8,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160034 : Forces 13 101 11 [3,1,10,0,0,8,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step340385 : Forces 13 101 13 [3,1,0,10,0,8,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340386 : Forces 13 101 13 [3,1,12,10,0,8,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step430346 : Forces 13 101 15 [3,1,0,10,12,8,5,6,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step430347 : Forces 13 101 15 [3,1,14,10,12,8,5,6,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step430348 : Forces 13 101 15 [3,1,0,10,12,8,5,6,14,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step443671 : Forces 13 101 16 [3,1,0,10,12,8,5,6,0,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443672 : Forces 13 101 16 [3,1,15,10,12,8,5,6,0,14,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step443673 : Forces 13 101 16 [3,1,0,10,12,8,5,6,15,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step430349 : Forces 13 101 15 [3,1,0,10,12,8,5,6,0,14,7,2] [] Required := by
  refine splitGap ?_ step443671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399319 : Forces 13 101 14 [3,1,0,10,12,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step430346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430348⟩, step430349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340387 : Forces 13 101 13 [3,1,0,10,12,8,5,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step399319
  decide +kernel

theorem step430350 : Forces 13 101 15 [3,1,0,10,0,8,5,6,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step430351 : Forces 13 101 15 [3,1,14,10,0,8,5,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step443674 : Forces 13 101 16 [3,1,0,10,14,8,5,6,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443675 : Forces 13 101 16 [3,1,15,10,14,8,5,6,12,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step443676 : Forces 13 101 16 [3,1,0,10,14,8,5,6,12,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step430352 : Forces 13 101 15 [3,1,0,10,14,8,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step443674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430353 : Forces 13 101 15 [3,1,0,10,0,8,5,6,12,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step399320 : Forces 13 101 14 [3,1,0,10,0,8,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step430350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430351⟩, True.intro⟩, step430352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340388 : Forces 13 101 13 [3,1,0,10,0,8,5,6,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step399320
  decide +kernel

theorem step340389 : Forces 13 101 13 [3,1,0,10,0,8,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step244352 : Forces 13 101 12 [3,1,0,10,0,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step340385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340386⟩, True.intro⟩, step340387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340388⟩, step340389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160035 : Forces 13 101 11 [3,1,0,10,0,8,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step244352
  decide +kernel

theorem step160036 : Forces 13 101 11 [3,1,0,0,10,8,5,6,0,0,7,2] [] Required := by
  refine priced 9999 [(159,p 0x1964c4a0624e312614929344818840c2),(317,p 0x1964c4a0624e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step160037 : Forces 13 101 11 [3,1,0,0,0,8,5,6,10,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step160038 : Forces 13 101 11 [3,1,0,0,0,8,5,6,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95556 : Forces 13 101 10 [3,1,0,0,0,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step160033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160034⟩, step160035⟩, step160036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160037⟩, step160038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46581 : Forces 13 101 9 [3,1,0,0,0,8,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95556
  decide +kernel

theorem step46582 : Forces 13 101 9 [3,1,0,0,0,0,5,6,8,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step160039 : Forces 13 101 11 [3,1,0,0,0,0,5,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step160040 : Forces 13 101 11 [3,1,10,0,0,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step340390 : Forces 13 101 13 [3,1,0,10,0,0,5,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step340391 : Forces 13 101 13 [3,1,12,10,0,0,5,6,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399321 : Forces 13 101 14 [3,1,0,10,12,0,5,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399322 : Forces 13 101 14 [3,1,13,10,12,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430354 : Forces 13 101 15 [3,1,0,10,12,13,5,6,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430355 : Forces 13 101 15 [3,1,14,10,12,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430356 : Forces 13 101 15 [3,1,0,10,12,13,5,6,14,8,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step399323 : Forces 13 101 14 [3,1,0,10,12,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step430354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399324 : Forces 13 101 14 [3,1,0,10,12,0,5,6,13,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340392 : Forces 13 101 13 [3,1,0,10,12,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step399321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399322⟩, True.intro⟩, True.intro⟩, step399323⟩, True.intro⟩, True.intro⟩, step399324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340393 : Forces 13 101 13 [3,1,0,10,0,12,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340394 : Forces 13 101 13 [3,1,0,10,0,0,5,6,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step244353 : Forces 13 101 12 [3,1,0,10,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step340390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340391⟩, True.intro⟩, step340392⟩, step340393⟩, True.intro⟩, True.intro⟩, step340394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160041 : Forces 13 101 11 [3,1,0,10,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step244353
  decide +kernel

theorem step340395 : Forces 13 101 13 [3,1,0,0,10,0,5,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step340396 : Forces 13 101 13 [3,1,12,0,10,0,5,6,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step399325 : Forces 13 101 14 [3,1,0,12,10,0,5,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399326 : Forces 13 101 14 [3,1,13,12,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430357 : Forces 13 101 15 [3,1,0,12,10,13,5,6,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430358 : Forces 13 101 15 [3,1,14,12,10,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430359 : Forces 13 101 15 [3,1,0,12,10,13,5,6,14,8,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step399327 : Forces 13 101 14 [3,1,0,12,10,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step430357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399328 : Forces 13 101 14 [3,1,0,12,10,0,5,6,13,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340397 : Forces 13 101 13 [3,1,0,12,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step399325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399326⟩, True.intro⟩, True.intro⟩, step399327⟩, True.intro⟩, True.intro⟩, step399328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340398 : Forces 13 101 13 [3,1,0,0,10,12,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340399 : Forces 13 101 13 [3,1,0,0,10,0,5,6,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step244354 : Forces 13 101 12 [3,1,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step340395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340396⟩, step340397⟩, True.intro⟩, step340398⟩, True.intro⟩, True.intro⟩, step340399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160042 : Forces 13 101 11 [3,1,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step244354
  decide +kernel

theorem step160043 : Forces 13 101 11 [3,1,0,0,0,10,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160044 : Forces 13 101 11 [3,1,0,0,0,0,5,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step95557 : Forces 13 101 10 [3,1,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step160039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160040⟩, step160041⟩, step160042⟩, step160043⟩, True.intro⟩, True.intro⟩, step160044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46583 : Forces 13 101 9 [3,1,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95557
  decide +kernel

theorem step20378 : Forces 13 101 8 [3,1,0,0,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step46577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46578⟩, step46579⟩, step46580⟩, step46581⟩, True.intro⟩, True.intro⟩, step46582⟩, step46583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20379 : Forces 13 101 8 [3,1,0,0,0,0,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20380 : Forces 13 101 8 [3,1,7,0,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2629254a41c9a268a41852082902),(555,p 0xcb2629254941c89e58a41852082102),(1111,p 0xc94a5084207962108),(556,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step46584 : Forces 13 101 9 [3,1,0,7,0,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46585 : Forces 13 101 9 [3,1,8,7,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step46586 : Forces 13 101 9 [3,1,0,7,8,0,5,0,6,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46587 : Forces 13 101 9 [3,1,0,7,0,8,5,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46588 : Forces 13 101 9 [3,1,0,7,0,0,5,8,6,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46589 : Forces 13 101 9 [3,1,0,7,0,0,5,0,6,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95558 : Forces 13 101 10 [3,1,0,7,0,0,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step95559 : Forces 13 101 10 [3,1,9,7,0,0,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244355 : Forces 13 101 12 [3,1,0,7,9,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244356 : Forces 13 101 12 [3,1,11,7,9,0,5,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step244357 : Forces 13 101 12 [3,1,0,7,9,11,5,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244358 : Forces 13 101 12 [3,1,0,7,9,0,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340400 : Forces 13 101 13 [3,1,0,7,9,0,5,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340401 : Forces 13 101 13 [3,1,12,7,9,0,5,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step340402 : Forces 13 101 13 [3,1,0,7,9,12,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340403 : Forces 13 101 13 [3,1,0,7,9,0,5,12,6,11,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244359 : Forces 13 101 12 [3,1,0,7,9,0,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step340400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340401⟩, True.intro⟩, True.intro⟩, step340402⟩, True.intro⟩, step340403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160045 : Forces 13 101 11 [3,1,0,7,9,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step244355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244356⟩, True.intro⟩, True.intro⟩, step244357⟩, True.intro⟩, step244358⟩, True.intro⟩, step244359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95560 : Forces 13 101 10 [3,1,0,7,9,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160045
  decide +kernel

theorem step244360 : Forces 13 101 12 [3,1,0,7,0,9,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244361 : Forces 13 101 12 [3,1,11,7,0,9,5,0,6,0,8,2] [] Required := by
  refine priced 10002 [(147,p 0xc98a493250712830f1ca40a51852882942),(1324,p 0x193149264a0e21061e3148),(147,p 0x192d49264a0e21061e3148),(441,p 0x14a51325071a2948)] ?_
  decide +kernel

theorem step340404 : Forces 13 101 13 [3,1,0,7,11,9,5,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340405 : Forces 13 101 13 [3,1,12,7,11,9,5,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step340406 : Forces 13 101 13 [3,1,0,7,11,9,5,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340407 : Forces 13 101 13 [3,1,0,7,11,9,5,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step244362 : Forces 13 101 12 [3,1,0,7,11,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step340404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340406⟩, True.intro⟩, step340407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340408 : Forces 13 101 13 [3,1,0,7,0,9,5,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340409 : Forces 13 101 13 [3,1,12,7,0,9,5,11,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340410 : Forces 13 101 13 [3,1,0,7,12,9,5,11,6,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340411 : Forces 13 101 13 [3,1,0,7,0,9,5,11,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step244363 : Forces 13 101 12 [3,1,0,7,0,9,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step340408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340409⟩, True.intro⟩, step340410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244364 : Forces 13 101 12 [3,1,0,7,0,9,5,0,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step160046 : Forces 13 101 11 [3,1,0,7,0,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step244360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244361⟩, True.intro⟩, step244362⟩, True.intro⟩, True.intro⟩, step244363⟩, True.intro⟩, step244364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95561 : Forces 13 101 10 [3,1,0,7,0,9,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160046
  decide +kernel

theorem step244365 : Forces 13 101 12 [3,1,0,7,0,0,5,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244366 : Forces 13 101 12 [3,1,11,7,0,0,5,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step244367 : Forces 13 101 12 [3,1,0,7,11,0,5,9,6,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step340412 : Forces 13 101 13 [3,1,0,7,0,11,5,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340413 : Forces 13 101 13 [3,1,12,7,0,11,5,9,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step340414 : Forces 13 101 13 [3,1,0,7,12,11,5,9,6,0,8,2] [] Required := by
  refine priced 28 [(2,p 0xc98a48c520528e2c518828c2),(1,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step340415 : Forces 13 101 13 [3,1,0,7,0,11,5,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step244368 : Forces 13 101 12 [3,1,0,7,0,11,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step340412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340413⟩, True.intro⟩, step340414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244369 : Forces 13 101 12 [3,1,0,7,0,0,5,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160047 : Forces 13 101 11 [3,1,0,7,0,0,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step244365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244366⟩, True.intro⟩, step244367⟩, step244368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95562 : Forces 13 101 10 [3,1,0,7,0,0,5,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160047
  decide +kernel

theorem step95563 : Forces 13 101 10 [3,1,0,7,0,0,5,0,6,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step46590 : Forces 13 101 9 [3,1,0,7,0,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step95558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95559⟩, True.intro⟩, step95560⟩, step95561⟩, True.intro⟩, step95562⟩, True.intro⟩, step95563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20381 : Forces 13 101 8 [3,1,0,7,0,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46585⟩, True.intro⟩, step46586⟩, step46587⟩, True.intro⟩, step46588⟩, True.intro⟩, step46589⟩, step46590⟩, True.intro⟩
  decide +kernel

end Pure13L101
