import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22515 : Forces 13 101 9 [1,2,0,7,0,0,0,0,0,4,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step22516 : Forces 13 101 9 [1,2,8,7,0,0,0,0,0,4,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22517 : Forces 13 101 9 [1,2,0,7,8,0,0,0,0,4,6,5] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step22518 : Forces 13 101 9 [1,2,0,7,0,8,0,0,0,4,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step50615 : Forces 13 101 10 [1,2,0,7,0,0,8,0,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50616 : Forces 13 101 10 [1,2,9,7,0,0,8,0,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50617 : Forces 13 101 10 [1,2,0,7,9,0,8,0,0,4,6,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step50618 : Forces 13 101 10 [1,2,0,7,0,9,8,0,0,4,6,5] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step253336 : Forces 13 101 13 [1,2,0,7,0,0,8,9,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253337 : Forces 13 101 13 [1,2,12,7,0,0,8,9,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349278 : Forces 13 101 14 [1,2,0,7,12,0,8,9,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349279 : Forces 13 101 14 [1,2,13,7,12,0,8,9,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404076 : Forces 13 101 15 [1,2,0,7,12,13,8,9,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404077 : Forces 13 101 15 [1,2,14,7,12,13,8,9,0,4,6,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404078 : Forces 13 101 15 [1,2,0,7,12,13,8,9,14,4,6,5] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step349280 : Forces 13 101 14 [1,2,0,7,12,13,8,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step404076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349281 : Forces 13 101 14 [1,2,0,7,12,0,8,9,13,4,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253338 : Forces 13 101 13 [1,2,0,7,12,0,8,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step349278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349279⟩, True.intro⟩, True.intro⟩, step349280⟩, True.intro⟩, True.intro⟩, step349281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349282 : Forces 13 101 14 [1,2,0,7,0,12,8,9,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349283 : Forces 13 101 14 [1,2,13,7,0,12,8,9,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349284 : Forces 13 101 14 [1,2,0,7,13,12,8,9,0,4,6,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step349285 : Forces 13 101 14 [1,2,0,7,0,12,8,9,13,4,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253339 : Forces 13 101 13 [1,2,0,7,0,12,8,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step349282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349283⟩, True.intro⟩, step349284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253340 : Forces 13 101 13 [1,2,0,7,0,0,8,9,12,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step166012 : Forces 13 101 12 [1,2,0,7,0,0,8,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step253336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253337⟩, True.intro⟩, step253338⟩, step253339⟩, True.intro⟩, True.intro⟩, step253340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101275 : Forces 13 101 11 [1,2,0,7,0,0,8,9,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166012
  decide +kernel

theorem step50619 : Forces 13 101 10 [1,2,0,7,0,0,8,9,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101275
  decide +kernel

theorem step50620 : Forces 13 101 10 [1,2,0,7,0,0,8,0,9,4,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22519 : Forces 13 101 9 [1,2,0,7,0,0,8,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step50615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50616⟩, True.intro⟩, step50617⟩, step50618⟩, True.intro⟩, step50619⟩, step50620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50621 : Forces 13 101 10 [1,2,0,7,0,0,0,8,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50622 : Forces 13 101 10 [1,2,9,7,0,0,0,8,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50623 : Forces 13 101 10 [1,2,0,7,9,0,0,8,0,4,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step50624 : Forces 13 101 10 [1,2,0,7,0,9,0,8,0,4,6,5] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step253341 : Forces 13 101 13 [1,2,0,7,0,0,9,8,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253342 : Forces 13 101 13 [1,2,12,7,0,0,9,8,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349286 : Forces 13 101 14 [1,2,0,7,12,0,9,8,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349287 : Forces 13 101 14 [1,2,13,7,12,0,9,8,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404079 : Forces 13 101 15 [1,2,0,7,12,13,9,8,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404080 : Forces 13 101 15 [1,2,14,7,12,13,9,8,0,4,6,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404081 : Forces 13 101 15 [1,2,0,7,12,13,9,8,14,4,6,5] [] Required := by
  refine collision 3 6 7 11 32 ?_
  decide +kernel

theorem step349288 : Forces 13 101 14 [1,2,0,7,12,13,9,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step404079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349289 : Forces 13 101 14 [1,2,0,7,12,0,9,8,13,4,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253343 : Forces 13 101 13 [1,2,0,7,12,0,9,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step349286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349287⟩, True.intro⟩, True.intro⟩, step349288⟩, True.intro⟩, True.intro⟩, step349289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253344 : Forces 13 101 13 [1,2,0,7,0,12,9,8,0,4,6,5] [] Required := by
  refine priced 10003 [(556,p 0x325a5025271e314824418820c2),(1111,p 0x1729281a294824418820c2)] ?_
  decide +kernel

theorem step253345 : Forces 13 101 13 [1,2,0,7,0,0,9,8,12,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step166013 : Forces 13 101 12 [1,2,0,7,0,0,9,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step253341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253342⟩, True.intro⟩, step253343⟩, step253344⟩, True.intro⟩, True.intro⟩, step253345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101276 : Forces 13 101 11 [1,2,0,7,0,0,9,8,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166013
  decide +kernel

theorem step50625 : Forces 13 101 10 [1,2,0,7,0,0,9,8,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101276
  decide +kernel

theorem step50626 : Forces 13 101 10 [1,2,0,7,0,0,0,8,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22520 : Forces 13 101 9 [1,2,0,7,0,0,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step50621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50622⟩, True.intro⟩, step50623⟩, step50624⟩, step50625⟩, True.intro⟩, step50626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22521 : Forces 13 101 9 [1,2,0,7,0,0,0,0,8,4,6,5] [] Required := by
  refine priced 9999 [(667,p 0xcaa89e39482c518828c2),(666,p 0xaa689e394824418820c2)] ?_
  decide +kernel

theorem step10535 : Forces 13 101 8 [1,2,0,7,0,0,0,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step22515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22516⟩, True.intro⟩, step22517⟩, step22518⟩, step22519⟩, step22520⟩, step22521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22522 : Forces 13 101 9 [1,2,0,0,7,0,0,0,0,4,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22523 : Forces 13 101 9 [1,2,8,0,7,0,0,0,0,4,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22524 : Forces 13 101 9 [1,2,0,8,7,0,0,0,0,4,6,5] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step22525 : Forces 13 101 9 [1,2,0,0,7,8,0,0,0,4,6,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step50627 : Forces 13 101 10 [1,2,0,0,7,0,8,0,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50628 : Forces 13 101 10 [1,2,9,0,7,0,8,0,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step253346 : Forces 13 101 13 [1,2,0,9,7,0,8,0,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253347 : Forces 13 101 13 [1,2,12,9,7,0,8,0,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349290 : Forces 13 101 14 [1,2,0,9,7,12,8,0,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349291 : Forces 13 101 14 [1,2,13,9,7,12,8,0,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404082 : Forces 13 101 15 [1,2,0,9,7,12,8,13,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404083 : Forces 13 101 15 [1,2,14,9,7,12,8,13,0,4,6,5] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404084 : Forces 13 101 15 [1,2,0,9,7,12,8,13,14,4,6,5] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step349292 : Forces 13 101 14 [1,2,0,9,7,12,8,13,0,4,6,5] [] Required := by
  refine splitGap ?_ step404082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349293 : Forces 13 101 14 [1,2,0,9,7,12,8,0,13,4,6,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step253348 : Forces 13 101 13 [1,2,0,9,7,12,8,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step349290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349292⟩, step349293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253349 : Forces 13 101 13 [1,2,0,9,7,0,8,12,0,4,6,5] [] Required := by
  refine priced 9999 [(833,p 0x64c4a0524e44831439882c518828c2),(834,p 0x29291e318a1c318818c2)] ?_
  decide +kernel

theorem step253350 : Forces 13 101 13 [1,2,0,9,7,0,8,0,12,4,6,5] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step166014 : Forces 13 101 12 [1,2,0,9,7,0,8,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step253346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253347⟩, True.intro⟩, True.intro⟩, step253348⟩, True.intro⟩, step253349⟩, step253350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101277 : Forces 13 101 11 [1,2,0,9,7,0,8,0,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166014
  decide +kernel

theorem step50629 : Forces 13 101 10 [1,2,0,9,7,0,8,0,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101277
  decide +kernel

theorem step50630 : Forces 13 101 10 [1,2,0,0,7,9,8,0,0,4,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step50631 : Forces 13 101 10 [1,2,0,0,7,0,8,9,0,4,6,5] [] Required := by
  refine priced 10003 [(667,p 0xc98940b49c890628f2c518828c2),(1333,p 0xa4a478c628b1c318818c2),(667,p 0x63182108)] ?_
  decide +kernel

theorem step50632 : Forces 13 101 10 [1,2,0,0,7,0,8,0,9,4,6,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22526 : Forces 13 101 9 [1,2,0,0,7,0,8,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step50627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50628⟩, step50629⟩, True.intro⟩, step50630⟩, True.intro⟩, step50631⟩, step50632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50633 : Forces 13 101 10 [1,2,0,0,7,0,0,8,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50634 : Forces 13 101 10 [1,2,9,0,7,0,0,8,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50635 : Forces 13 101 10 [1,2,0,9,7,0,0,8,0,4,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step253351 : Forces 13 101 13 [1,2,0,0,7,9,0,8,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253352 : Forces 13 101 13 [1,2,12,0,7,9,0,8,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349294 : Forces 13 101 14 [1,2,0,12,7,9,0,8,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349295 : Forces 13 101 14 [1,2,13,12,7,9,0,8,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404085 : Forces 13 101 15 [1,2,0,12,7,9,13,8,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404086 : Forces 13 101 15 [1,2,14,12,7,9,13,8,0,4,6,5] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step404087 : Forces 13 101 15 [1,2,0,12,7,9,13,8,14,4,6,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step349296 : Forces 13 101 14 [1,2,0,12,7,9,13,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step404085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349297 : Forces 13 101 14 [1,2,0,12,7,9,0,8,13,4,6,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step253353 : Forces 13 101 13 [1,2,0,12,7,9,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step349294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349296⟩, True.intro⟩, step349297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253354 : Forces 13 101 13 [1,2,0,0,7,9,12,8,0,4,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step253355 : Forces 13 101 13 [1,2,0,0,7,9,0,8,12,4,6,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step166015 : Forces 13 101 12 [1,2,0,0,7,9,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step253351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253352⟩, step253353⟩, True.intro⟩, True.intro⟩, step253354⟩, True.intro⟩, step253355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101278 : Forces 13 101 11 [1,2,0,0,7,9,0,8,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166015
  decide +kernel

theorem step50636 : Forces 13 101 10 [1,2,0,0,7,9,0,8,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101278
  decide +kernel

theorem step50637 : Forces 13 101 10 [1,2,0,0,7,0,9,8,0,4,6,5] [] Required := by
  refine priced 10003 [(667,p 0xc98940b49c890628f2c518828c2),(1333,p 0xa4a478c628b1c318818c2),(667,p 0x63182108)] ?_
  decide +kernel

theorem step50638 : Forces 13 101 10 [1,2,0,0,7,0,0,8,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22527 : Forces 13 101 9 [1,2,0,0,7,0,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step50633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50634⟩, step50635⟩, True.intro⟩, step50636⟩, step50637⟩, True.intro⟩, step50638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22528 : Forces 13 101 9 [1,2,0,0,7,0,0,0,8,4,6,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10536 : Forces 13 101 8 [1,2,0,0,7,0,0,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step22522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22523⟩, step22524⟩, True.intro⟩, step22525⟩, step22526⟩, step22527⟩, step22528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22529 : Forces 13 101 9 [1,2,0,0,0,7,0,0,0,4,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22530 : Forces 13 101 9 [1,2,8,0,0,7,0,0,0,4,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22531 : Forces 13 101 9 [1,2,0,8,0,7,0,0,0,4,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step22532 : Forces 13 101 9 [1,2,0,0,8,7,0,0,0,4,6,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step22533 : Forces 13 101 9 [1,2,0,0,0,7,8,0,0,4,6,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step50639 : Forces 13 101 10 [1,2,0,0,0,7,0,8,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50640 : Forces 13 101 10 [1,2,9,0,0,7,0,8,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50641 : Forces 13 101 10 [1,2,0,9,0,7,0,8,0,4,6,5] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step253356 : Forces 13 101 13 [1,2,0,0,9,7,0,8,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253357 : Forces 13 101 13 [1,2,12,0,9,7,0,8,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349298 : Forces 13 101 14 [1,2,0,12,9,7,0,8,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349299 : Forces 13 101 14 [1,2,13,12,9,7,0,8,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349300 : Forces 13 101 14 [1,2,0,12,9,7,13,8,0,4,6,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step349301 : Forces 13 101 14 [1,2,0,12,9,7,0,8,13,4,6,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step253358 : Forces 13 101 13 [1,2,0,12,9,7,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step349298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349300⟩, True.intro⟩, step349301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253359 : Forces 13 101 13 [1,2,0,0,9,7,12,8,0,4,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step253360 : Forces 13 101 13 [1,2,0,0,9,7,0,8,12,4,6,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step166016 : Forces 13 101 12 [1,2,0,0,9,7,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step253356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253357⟩, step253358⟩, True.intro⟩, True.intro⟩, step253359⟩, True.intro⟩, step253360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101279 : Forces 13 101 11 [1,2,0,0,9,7,0,8,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166016
  decide +kernel

theorem step50642 : Forces 13 101 10 [1,2,0,0,9,7,0,8,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101279
  decide +kernel

theorem step50643 : Forces 13 101 10 [1,2,0,0,0,7,9,8,0,4,6,5] [] Required := by
  refine priced 10000 [(1667,p 0x2e4a5034b1c318818c2),(1666,p 0x52523491c318818c2),(1667,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step50644 : Forces 13 101 10 [1,2,0,0,0,7,0,8,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22534 : Forces 13 101 9 [1,2,0,0,0,7,0,8,0,4,6,5] [] Required := by
  refine splitGap ?_ step50639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50640⟩, step50641⟩, step50642⟩, True.intro⟩, step50643⟩, True.intro⟩, step50644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22535 : Forces 13 101 9 [1,2,0,0,0,7,0,0,8,4,6,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10537 : Forces 13 101 8 [1,2,0,0,0,7,0,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step22529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22530⟩, step22531⟩, step22532⟩, True.intro⟩, step22533⟩, step22534⟩, step22535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22536 : Forces 13 101 9 [1,2,0,0,0,0,7,0,0,4,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22537 : Forces 13 101 9 [1,2,8,0,0,0,7,0,0,4,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step50645 : Forces 13 101 10 [1,2,0,8,0,0,7,0,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50646 : Forces 13 101 10 [1,2,9,8,0,0,7,0,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step253361 : Forces 13 101 13 [1,2,0,8,9,0,7,0,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253362 : Forces 13 101 13 [1,2,12,8,9,0,7,0,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349302 : Forces 13 101 14 [1,2,0,8,9,12,7,0,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349303 : Forces 13 101 14 [1,2,13,8,9,12,7,0,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404088 : Forces 13 101 15 [1,2,0,8,9,12,7,13,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404089 : Forces 13 101 15 [1,2,14,8,9,12,7,13,0,4,6,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step404090 : Forces 13 101 15 [1,2,0,8,9,12,7,13,14,4,6,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step349304 : Forces 13 101 14 [1,2,0,8,9,12,7,13,0,4,6,5] [] Required := by
  refine splitGap ?_ step404088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349305 : Forces 13 101 14 [1,2,0,8,9,12,7,0,13,4,6,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step253363 : Forces 13 101 13 [1,2,0,8,9,12,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step349302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349304⟩, step349305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349306 : Forces 13 101 14 [1,2,0,8,9,0,7,12,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349307 : Forces 13 101 14 [1,2,13,8,9,0,7,12,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404091 : Forces 13 101 15 [1,2,0,8,9,13,7,12,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404092 : Forces 13 101 15 [1,2,14,8,9,13,7,12,0,4,6,5] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step404093 : Forces 13 101 15 [1,2,0,8,9,13,7,12,14,4,6,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step349308 : Forces 13 101 14 [1,2,0,8,9,13,7,12,0,4,6,5] [] Required := by
  refine splitGap ?_ step404091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349309 : Forces 13 101 14 [1,2,0,8,9,0,7,12,13,4,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253364 : Forces 13 101 13 [1,2,0,8,9,0,7,12,0,4,6,5] [] Required := by
  refine splitGap ?_ step349306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349307⟩, True.intro⟩, True.intro⟩, step349308⟩, True.intro⟩, True.intro⟩, step349309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253365 : Forces 13 101 13 [1,2,0,8,9,0,7,0,12,4,6,5] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2)] ?_
  decide +kernel

theorem step166017 : Forces 13 101 12 [1,2,0,8,9,0,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step253361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253362⟩, True.intro⟩, True.intro⟩, step253363⟩, True.intro⟩, step253364⟩, step253365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101280 : Forces 13 101 11 [1,2,0,8,9,0,7,0,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166017
  decide +kernel

theorem step50647 : Forces 13 101 10 [1,2,0,8,9,0,7,0,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101280
  decide +kernel

theorem step50648 : Forces 13 101 10 [1,2,0,8,0,9,7,0,0,4,6,5] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step253366 : Forces 13 101 13 [1,2,0,8,0,0,7,9,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253367 : Forces 13 101 13 [1,2,12,8,0,0,7,9,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349310 : Forces 13 101 14 [1,2,0,8,12,0,7,9,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349311 : Forces 13 101 14 [1,2,13,8,12,0,7,9,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349312 : Forces 13 101 14 [1,2,0,8,12,13,7,9,0,4,6,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step349313 : Forces 13 101 14 [1,2,0,8,12,0,7,9,13,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step253368 : Forces 13 101 13 [1,2,0,8,12,0,7,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step349310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349311⟩, True.intro⟩, True.intro⟩, step349312⟩, True.intro⟩, True.intro⟩, step349313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349314 : Forces 13 101 14 [1,2,0,8,0,12,7,9,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349315 : Forces 13 101 14 [1,2,13,8,0,12,7,9,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404094 : Forces 13 101 15 [1,2,0,8,13,12,7,9,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404095 : Forces 13 101 15 [1,2,14,8,13,12,7,9,0,4,6,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404096 : Forces 13 101 15 [1,2,0,8,13,12,7,9,14,4,6,5] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step349316 : Forces 13 101 14 [1,2,0,8,13,12,7,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step404094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349317 : Forces 13 101 14 [1,2,0,8,0,12,7,9,13,4,6,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step253369 : Forces 13 101 13 [1,2,0,8,0,12,7,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step349314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349315⟩, True.intro⟩, step349316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253370 : Forces 13 101 13 [1,2,0,8,0,0,7,9,12,4,6,5] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step166018 : Forces 13 101 12 [1,2,0,8,0,0,7,9,0,4,6,5] [] Required := by
  refine splitGap ?_ step253366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253367⟩, True.intro⟩, step253368⟩, step253369⟩, True.intro⟩, True.intro⟩, step253370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101281 : Forces 13 101 11 [1,2,0,8,0,0,7,9,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166018
  decide +kernel

theorem step50649 : Forces 13 101 10 [1,2,0,8,0,0,7,9,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101281
  decide +kernel

theorem step50650 : Forces 13 101 10 [1,2,0,8,0,0,7,0,9,4,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22538 : Forces 13 101 9 [1,2,0,8,0,0,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step50645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50646⟩, True.intro⟩, step50647⟩, step50648⟩, True.intro⟩, step50649⟩, step50650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50651 : Forces 13 101 10 [1,2,0,0,8,0,7,0,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50652 : Forces 13 101 10 [1,2,9,0,8,0,7,0,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step253371 : Forces 13 101 13 [1,2,0,9,8,0,7,0,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253372 : Forces 13 101 13 [1,2,12,9,8,0,7,0,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349318 : Forces 13 101 14 [1,2,0,9,8,12,7,0,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349319 : Forces 13 101 14 [1,2,13,9,8,12,7,0,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349320 : Forces 13 101 14 [1,2,0,9,8,12,7,13,0,4,6,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step349321 : Forces 13 101 14 [1,2,0,9,8,12,7,0,13,4,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253373 : Forces 13 101 13 [1,2,0,9,8,12,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step349318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349320⟩, step349321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349322 : Forces 13 101 14 [1,2,0,9,8,0,7,12,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349323 : Forces 13 101 14 [1,2,13,9,8,0,7,12,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404097 : Forces 13 101 15 [1,2,0,9,8,13,7,12,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404098 : Forces 13 101 15 [1,2,14,9,8,13,7,12,0,4,6,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step404099 : Forces 13 101 15 [1,2,0,9,8,13,7,12,14,4,6,5] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step349324 : Forces 13 101 14 [1,2,0,9,8,13,7,12,0,4,6,5] [] Required := by
  refine splitGap ?_ step404097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349325 : Forces 13 101 14 [1,2,0,9,8,0,7,12,13,4,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253374 : Forces 13 101 13 [1,2,0,9,8,0,7,12,0,4,6,5] [] Required := by
  refine splitGap ?_ step349322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349323⟩, True.intro⟩, True.intro⟩, step349324⟩, True.intro⟩, True.intro⟩, step349325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253375 : Forces 13 101 13 [1,2,0,9,8,0,7,0,12,4,6,5] [] Required := by
  refine priced 5002 [(278,p 0x325a0e44831439882c518828c2),(833,p 0x1121071e318a1c318818c2),(278,p 0x8420318c)] ?_
  decide +kernel

theorem step166019 : Forces 13 101 12 [1,2,0,9,8,0,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step253371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253372⟩, True.intro⟩, True.intro⟩, step253373⟩, True.intro⟩, step253374⟩, step253375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101282 : Forces 13 101 11 [1,2,0,9,8,0,7,0,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166019
  decide +kernel

theorem step50653 : Forces 13 101 10 [1,2,0,9,8,0,7,0,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101282
  decide +kernel

theorem step50654 : Forces 13 101 10 [1,2,0,0,8,9,7,0,0,4,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step50655 : Forces 13 101 10 [1,2,0,0,8,0,7,9,0,4,6,5] [] Required := by
  refine priced 10003 [(667,p 0xc98940b49c890628f2c518828c2),(1333,p 0xa4a478c628b1c318818c2),(667,p 0x63182108)] ?_
  decide +kernel

theorem step50656 : Forces 13 101 10 [1,2,0,0,8,0,7,0,9,4,6,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22539 : Forces 13 101 9 [1,2,0,0,8,0,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step50651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50652⟩, step50653⟩, True.intro⟩, step50654⟩, True.intro⟩, step50655⟩, step50656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22540 : Forces 13 101 9 [1,2,0,0,0,8,7,0,0,4,6,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step22541 : Forces 13 101 9 [1,2,0,0,0,0,7,8,0,4,6,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step22542 : Forces 13 101 9 [1,2,0,0,0,0,7,0,8,4,6,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10538 : Forces 13 101 8 [1,2,0,0,0,0,7,0,0,4,6,5] [] Required := by
  refine splitGap ?_ step22536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22537⟩, step22538⟩, step22539⟩, step22540⟩, True.intro⟩, step22541⟩, step22542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
